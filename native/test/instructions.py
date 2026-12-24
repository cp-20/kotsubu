"""Check how symbolic.py treats each instruction, before prove.py relies on it.

    instructions.py DIRECTORY

This writes random programs with a few instructions each. symbolic.py executes
them with unknown numbers, and simplifies what it finds. z3 has to prove that the
results are those of the plain definitions here, which follow the specification:
https://webassembly.github.io/spec/core/exec/numerics.html. replay.mjs repeats
the programs with numbers in a real engine.
"""
import json
import multiprocessing
import operator
import os
import random
import sys
import z3
from symbolic import Module, run

IN, OUT = 0x100000, 0x130000
INPUTS = 80  # bytes
SHAPES = {'i8x16': 8, 'i16x8': 16, 'i32x4': 32, 'i64x2': 64}
SIZES = {'i32': 32, 'i64': 64, 'v128': 128}

# ---- Definitions ----


def split(x, bits):
    """The lanes of a vector, or any parts of a number"""
    return [z3.Extract(i + bits - 1, i, x) for i in range(0, x.size(), bits)]


def joined(lanes):
    lanes = [*lanes]
    return z3.Concat(*reversed(lanes)) if len(lanes) > 1 else lanes[0]


def wide(x, bits, signed):
    return (z3.SignExt if signed else z3.ZeroExt)(bits - x.size(), x)


def limited(x, bits, signed):
    """A number with a sign, saturated to fewer bits"""
    low, high = (-1 << bits - 1, (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
    return z3.Extract(bits - 1, 0, z3.If(x < low, z3.BitVecVal(low, x.size()), z3.If(x > high, z3.BitVecVal(high, x.size()), x)))


def number(condition, bits=32):
    return z3.If(condition, z3.BitVecVal(1, bits), z3.BitVecVal(0, bits))


def ones(x):
    return sum((wide(bit, x.size(), False) for bit in split(x, 1)), z3.BitVecVal(0, x.size()))


def zeros(bits_in_order):
    """How many bits come before the first one that is set"""
    count, result = len(bits_in_order), z3.BitVecVal(len(bits_in_order), len(bits_in_order))
    for i in range(count - 1, -1, -1):
        result = z3.If(bits_in_order[i] == 1, z3.BitVecVal(i, count), result)
    return result


ORDER = {
    'eq': operator.eq, 'ne': operator.ne, 'lt_s': operator.lt, 'gt_s': operator.gt, 'le_s': operator.le, 'ge_s': operator.ge,
    'lt_u': z3.ULT, 'gt_u': z3.UGT, 'le_u': z3.ULE, 'ge_u': z3.UGE,
}
SHIFTS = {'shl': operator.lshift, 'shr_s': operator.rshift, 'shr_u': z3.LShR}
ONE = {'neg': lambda x: ~x + 1, 'abs': lambda x: z3.If(x < 0, ~x + 1, x)}


def exactly(f, signed):
    """The exact result of f in more bits, back in as many as before"""
    return lambda x, y: limited(f(wide(x, 2 * x.size(), signed), wide(y, 2 * x.size(), signed)), x.size(), signed)


TWO = {
    'add': operator.add, 'sub': operator.sub, 'mul': operator.mul,
    'min_s': lambda x, y: z3.If(x < y, x, y), 'max_s': lambda x, y: z3.If(x < y, y, x),
    'min_u': lambda x, y: z3.If(z3.ULT(x, y), x, y), 'max_u': lambda x, y: z3.If(z3.ULT(x, y), y, x),
    'add_sat_s': exactly(operator.add, True), 'add_sat_u': exactly(operator.add, False),
    'sub_sat_s': exactly(operator.sub, True), 'sub_sat_u': exactly(operator.sub, False),
    'avgr_u': lambda x, y: z3.Extract(x.size() - 1, 0, z3.LShR(wide(x, 32, False) + wide(y, 32, False) + 1, 1)),
    'q15mulr_sat_s': lambda x, y: limited(wide(x, 64, True) * wide(y, 64, True) + (1 << 14) >> 15, 16, True),
    **{name: lambda x, y, f=f: z3.If(f(x, y), z3.BitVecVal(-1, x.size()), z3.BitVecVal(0, x.size())) for name, f in ORDER.items()},
}
UNKNOWN = {'i8x16': {'mul', 'q15mulr_sat_s'}, 'i16x8': set(), 'i32x4': {name for name in TWO if 'sat' in name or 'avgr' in name},
           'i64x2': {name for name in TWO if name[-2:] == '_u' or 'sat' in name or 'min' in name or 'max' in name}}

# Each instruction: the kinds of what it takes and gives, how to choose numbers
# in the instruction itself, and its definition, which gets these first
INSTRUCTIONS = {}


def define(name, takes, gives, f, choose=lambda: []):
    INSTRUCTIONS[name] = takes, gives, choose, f


def lane(count):
    return lambda: [random.randrange(count)]


for shape, bits in SHAPES.items():
    count = 128 // bits
    kind, half = 'i64' if bits == 64 else 'i32', next((name for name, size in SHAPES.items() if size == bits // 2), None)
    each = lambda f, bits=bits: lambda _, *v: joined(f(*x) for x in zip(*(split(x, bits) for x in v)))
    for name, f in ONE.items():
        define(f'{shape}.{name}', ['v128'], 'v128', each(f))
    for name, f in TWO.items():
        if name not in UNKNOWN[shape]:
            define(f'{shape}.{name}', ['v128'] * 2, 'v128', each(f))
    for name, f in SHIFTS.items():
        define(f'{shape}.{name}', ['v128', 'count'], 'v128', lambda _, v, n, f=f, bits=bits: joined(
            f(x, z3.BitVecVal(n % bits, bits)) for x in split(v, bits)))
    define(f'{shape}.splat', [kind], 'v128', lambda _, x, bits=bits, count=count: joined([z3.Extract(bits - 1, 0, x)] * count))
    define(f'{shape}.replace_lane', ['v128', kind], 'v128', lambda n, v, x, bits=bits: joined(
        z3.Extract(bits - 1, 0, x) if i == n[0] else y for i, y in enumerate(split(v, bits))), lane(count))
    for sign in ('_s', '_u') if bits < 32 else ('',):
        define(f'{shape}.extract_lane{sign}', ['v128'], kind, lambda n, v, bits=bits, sign=sign: wide(
            split(v, bits)[n[0]], max(bits, 32), sign == '_s'), lane(count))
    define(f'{shape}.all_true', ['v128'], 'i32', lambda _, v, bits=bits: number(z3.And(*(x != 0 for x in split(v, bits)))))
    define(f'{shape}.bitmask', ['v128'], 'i32', lambda _, v, bits=bits: sum(
        z3.If(x < 0, z3.BitVecVal(1 << i, 32), z3.BitVecVal(0, 32)) for i, x in enumerate(split(v, bits))))
    for sign in ('_s', '_u') if half else ():
        halves = lambda v, bits=bits, sign=sign: [wide(x, bits, sign == '_s') for x in split(v, bits // 2)]
        for part, start in (('low', 0), ('high', count)):
            define(f'{shape}.extend_{part}_{half}{sign}', ['v128'], 'v128', lambda _, v, halves=halves, start=start, count=count: joined(
                halves(v)[start:start + count]))
            define(f'{shape}.extmul_{part}_{half}{sign}', ['v128'] * 2, 'v128', lambda _, a, b, halves=halves, start=start, count=count: joined(
                x * y for x, y in [*zip(halves(a), halves(b))][start:start + count]))
        if bits < 64:
            define(f'{shape}.extadd_pairwise_{half}{sign}', ['v128'], 'v128', lambda _, v, halves=halves: joined(
                x + y for x, y in zip(halves(v)[::2], halves(v)[1::2])))
            define(f'{half}.narrow_{shape}{sign}', ['v128'] * 2, 'v128', lambda _, a, b, bits=bits, sign=sign: joined(
                limited(x, bits // 2, sign == '_s') for x in split(a, bits) + split(b, bits)))
define('i32x4.dot_i16x8_s', ['v128'] * 2, 'v128', lambda _, a, b: joined(
    wide(a0, 32, True) * wide(b0, 32, True) + wide(a1, 32, True) * wide(b1, 32, True)
    for a0, b0, a1, b1 in zip(*(split(x, 16)[i::2] for i in (0, 1) for x in (a, b)))))
define('i8x16.popcnt', ['v128'], 'v128', lambda _, v: joined(map(ones, split(v, 8))))
define('i8x16.swizzle', ['v128', 'places'], 'v128', lambda _, v, places: joined(
    split(v, 8)[place] if place < 16 else z3.BitVecVal(0, 8) for place in places))
define('i8x16.shuffle', ['v128'] * 2, 'v128', lambda n, a, b: joined((split(a, 8) + split(b, 8))[i] for i in n),
       lambda: random.choice((lambda: random.choices(range(32), k=16), lambda: [*range(random.randrange(17), 32)][:16],
                              lambda: [4 * i + k for i in random.choices(range(8), k=4) for k in range(4)]))())
define('v128.and', ['v128'] * 2, 'v128', lambda _, a, b: a & b)
define('v128.or', ['v128'] * 2, 'v128', lambda _, a, b: a | b)
define('v128.xor', ['v128'] * 2, 'v128', lambda _, a, b: a ^ b)
define('v128.andnot', ['v128'] * 2, 'v128', lambda _, a, b: a & ~b)
define('v128.not', ['v128'], 'v128', lambda _, a: ~a)
define('v128.bitselect', ['v128'] * 3, 'v128', lambda _, a, b, c: a & c | b & ~c)
define('v128.any_true', ['v128'], 'i32', lambda _, a: number(a != 0))

for kind, bits in (('i32', 32), ('i64', 64)):
    for name, f in {'add': operator.add, 'sub': operator.sub, 'mul': operator.mul, 'and': operator.and_, 'or': operator.or_, 'xor': operator.xor,
                    'rotl': z3.RotateLeft, 'rotr': z3.RotateRight}.items():
        define(f'{kind}.{name}', [kind] * 2, kind, lambda _, a, b, f=f: f(a, b))
    for name, f in SHIFTS.items():
        define(f'{kind}.{name}', [kind] * 2, kind, lambda _, a, b, f=f, bits=bits: f(a, z3.URem(b, z3.BitVecVal(bits, bits))))
    for name, f in ORDER.items():
        define(f'{kind}.{name}', [kind] * 2, 'i32', lambda _, a, b, f=f: number(f(a, b)))
    # The quotient is rounded towards zero, and the rest belongs to that.
    for name, f in {'div_s': operator.truediv, 'div_u': z3.UDiv, 'rem_s': z3.SRem, 'rem_u': z3.URem}.items():
        define(f'{kind}.{name}', [kind, 'divisor'], kind, lambda _, a, b, f=f, bits=bits: f(a, z3.BitVecVal(b, bits)))
    define(f'{kind}.eqz', [kind], 'i32', lambda _, a: number(a == 0))
    define(f'{kind}.popcnt', [kind], kind, lambda _, a: ones(a))
    define(f'{kind}.ctz', [kind], kind, lambda _, a: zeros(split(a, 1)))
    define(f'{kind}.clz', [kind], kind, lambda _, a: zeros(split(a, 1)[::-1]))
    for size in (8, 16) if bits == 32 else (8, 16, 32):
        define(f'{kind}.extend{size}_s', [kind], kind, lambda _, a, size=size, bits=bits: wide(z3.Extract(size - 1, 0, a), bits, True))
define('i32.wrap_i64', ['i64'], 'i32', lambda _, a: z3.Extract(31, 0, a))
define('i64.extend_i32_s', ['i32'], 'i64', lambda _, a: wide(a, 64, True))
define('i64.extend_i32_u', ['i32'], 'i64', lambda _, a: wide(a, 64, False))


def loaded(n, bits):
    """Numbers from the inputs, the first byte is the lowest one."""
    return z3.Extract(8 * n[0] + bits - 1, 8 * n[0], MEMORY)


MEMORY = z3.Concat(*(z3.BitVec(f'x{i}', 8) for i in reversed(range(INPUTS))))
place = lambda: [random.randrange(INPUTS - 15)]
for kind, bits in SIZES.items():
    define(f'{kind}.load', [], kind, lambda n, bits=bits: loaded(n, bits), place)
    for size in (8, 16, 32):
        for sign in ('_s', '_u') if size < bits < 128 else ():
            define(f'{kind}.load{size}{sign}', [], kind, lambda n, size=size, bits=bits, sign=sign: wide(loaded(n, size), bits, sign == '_s'), place)
for sign in ('_s', '_u'):
    for size, count in ((8, 8), (16, 4), (32, 2)):
        define(f'v128.load{size}x{count}{sign}', [], 'v128', lambda n, size=size, sign=sign: joined(
            wide(x, 2 * size, sign == '_s') for x in split(loaded(n, 64), size)), place)
for size in (8, 16, 32, 64):
    define(f'v128.load{size}_splat', [], 'v128', lambda n, size=size: joined([loaded(n, size)] * (128 // size)), place)
    define(f'v128.load{size}_lane', ['v128'], 'v128', lambda n, v, size=size: joined(
        loaded(n, size) if i == n[1] else x for i, x in enumerate(split(v, size))), lambda size=size: place() + [random.randrange(128 // size)])
for size in (32, 64):
    define(f'v128.load{size}_zero', [], 'v128', lambda n, size=size: wide(loaded(n, size), 128, False), place)
# What these store. For them, the kind of the result is its number of bits.
for kind, bits in SIZES.items():
    define(f'{kind}.store', [kind], bits, lambda _, x: x)
    for size in (8, 16, 32):
        if size < bits < 128:
            define(f'{kind}.store{size}', [kind], size, lambda _, x, size=size: z3.Extract(size - 1, 0, x))
for size in (8, 16, 32, 64):
    define(f'v128.store{size}_lane', ['v128'], size, lambda n, v, size=size: split(v, size)[n[0]], lane(128 // size) if size else None)
# The proofs also use these, which need no definition: they are part of every
# program, or replay.mjs sees whether they do the right thing.
KNOWN = {*INSTRUCTIONS, 'i32.const', 'i64.const', 'v128.const'}


# ---- Programs ----

def constant(kind):
    """A constant as text and as a number. Many are special in some way."""
    bits = SIZES[kind]
    size = random.choice([x for x in (8, 16, 32, 64) if x <= bits])
    some = lambda: random.choice((0, 1, -1, 1 << size - 1, (1 << size - 1) - 1, 2, 3, 255, 128, random.getrandbits(size))) & (1 << size) - 1
    lanes = [some()] * (bits // size) if random.random() < 0.7 else [some() for _ in range(bits // size)]
    value = sum(x << i * size for i, x in enumerate(lanes))
    words = ' '.join(hex(value >> i & 0xffffffff) for i in range(0, bits, 32)) if kind == 'v128' else hex(value)
    return f'({kind}.const {"i32x4 " if kind == "v128" else ""}{words})', z3.BitVecVal(value, bits)


def expression(kind, depth):
    """A random expression as text, and what it is by definition"""
    if not depth or random.random() < 0.15:
        return constant(kind) if random.random() < 0.3 else apply(f'{kind}.load', 0)
    if random.random() < 0.2:
        # A sum or product with three parts
        name = random.choice([name for name, (_, gives, _, _) in INSTRUCTIONS.items() if gives == kind and name.endswith(('.add', '.mul'))])
        return apply(name, depth, apply(name, depth))
    return apply(random.choice([name for name, (_, gives, _, _) in INSTRUCTIONS.items() if gives == kind]), depth)


def apply(name, depth, first=None):
    """An instruction with random operands, or with this one as the first"""
    takes, gives, choose, f = INSTRUCTIONS[name]
    numbers, texts, values = choose(), [], []
    for kind in takes:
        if first and not texts:
            text, value = first
        elif kind == 'count':
            n = random.choice((*range(8), 8, 16, 24, 32, 15, 31, 64, random.randrange(256)))
            text, value = f'(i32.const {n})', n
        elif kind == 'places':
            value = random.choice((lambda: random.choices(range(20), k=16), lambda: [3, 255] * 8, lambda: [*range(5, 16)] + [255] * 5))()
            text = f'(v128.const i8x16 {" ".join(map(str, value))})'
        elif kind == 'divisor':
            value = random.choice((1, 2, 3, 5, 7, 10, 255, 256, 65535, (1 << 31) - 1))
            text = f'({name[:3]}.const {value})'
        else:
            text, value = expression(kind, depth - 1)
        texts.append(text)
        values.append(value)
    if '.load' in name:
        plain, texts = [f'offset={numbers[0]}', *map(str, numbers[1:])], ['(local.get $0)', *texts]
    else:
        plain, texts = map(str, numbers), ['(local.get $1)', *texts] if '.store' in name else texts
    return f'({" ".join([name, *plain, *texts])})', f(numbers, *values)


def module_of(count):
    """A module with programs for each instruction, and their results"""
    functions, results = [], {}
    for name in INSTRUCTIONS:
        for i in range(count):
            text, value = apply(name, (1, 1, 2, 3)[i % 4])
            if '.store' not in name:
                text = f'({INSTRUCTIONS[name][1]}.store (local.get $1) {text})'
            title = f'{name}.{i}'
            functions.append(f' (func ${title} (param $0 i32) (param $1 i32)\n  {text}\n )')
            results[title] = value
    exports = [f' (export "{title}" (func ${title}))' for title in results]
    return '\n'.join(['(module', ' (global $__stack_pointer (mut i32) (i32.const 66560))', ' (memory $0 258 258)',
                      ' (export "memory" (memory $0))', *exports, *functions, ')', '']), results


def checked(title):
    """Whether z3 has proven that a program does what its definition says, and
    some runs of it. If that was too hard, these runs are what was compared."""
    from prove import Recorder, recorded, rehearse  # prove.py needs the list of instructions from this file.
    def prepare(m):
        m.write(IN, [z3.BitVec(f'x{i}', 8) for i in range(INPUTS)])
        return IN, OUT
    random.seed(title)
    value = RESULTS[title]
    [machine] = run(PROGRAMS, title, prepare, Recorder)
    size = value.size()
    if machine.written != {*range(OUT, OUT + size // 8)}:
        return f'{title} stores {len(machine.written)} bytes instead of {size // 8}'
    [found] = machine.read(OUT, 1, size)
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', 1_000_000)
    solver.add(found != value)
    answer = solver.check()
    if answer == z3.sat:
        return f'{title} is not what its definition says: {found} for {solver.model()}'
    rehearse(machine)
    for values, _, _ in machine.rehearsals:
        if not z3.is_true(z3.simplify(z3.substitute(found == value, *values))):
            return f'{title} is not what its definition says for {values}'
    return answer == z3.unsat, [*recorded(machine, 'PROGRAMS')]


RESULTS = {}


def main():
    global PROGRAMS
    [directory] = sys.argv[1:]
    random.seed(1)
    text, results = module_of(8)
    PROGRAMS = Module(text)
    RESULTS.update(results)
    proven, runs = 0, []
    with multiprocessing.get_context('fork').Pool(len(os.sched_getaffinity(0))) as pool:
        for answer in pool.imap(checked, results, 16):
            if isinstance(answer, str):
                sys.exit(answer)
            proven += answer[0]
            runs += answer[1]
    with open(f'{directory}/PROGRAMS.wat', 'w') as file:
        file.write(text)
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(runs, file)
    print(f'{len(INSTRUCTIONS)} instructions do what their definitions say in {proven} random programs for all inputs, '
          f'and in {len(results) - proven} programs, which are too hard for z3, for some.')


if __name__ == '__main__':
    main()
