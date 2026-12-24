"""Execute functions of a Wasm module with unknown data in memory.

Addresses, sizes and options are numbers, samples are z3 variables. After the
run, the memory holds formulas for the results. Where a branch depends on the
data, run() follows both ways and yields each one with its condition.

The module comes as the text that wasm-dis prints. An integer is a number or a
bit vector, and a v128 is a list of 16 bytes. A byte is a number or (term, i),
the byte i of a term, so that terms stay whole when shuffles move their bytes.

terms.py and instructions.py check this file, prove.py uses it.
"""
import functools
import math
import operator
import re
import z3

TOKEN = re.compile(r';;[^\n]*|([()])|("(?:[^"\\]|\\.)*")|([^\s()";]+)')
ESCAPE = re.compile(rb'\\([0-9a-f]{2}|.)', re.S)
NAMED = {b't': b'\t', b'n': b'\n', b'r': b'\r'}
STACK = 65536  # emcc's default


def parse(text):
    stack = [[]]
    for token in TOKEN.finditer(text):
        paren, string, atom = token.groups()
        if paren == '(':
            stack.append([])
        elif paren:
            done = stack.pop()
            stack[-1].append(done)
        elif string:
            stack[-1].append(ESCAPE.sub(lambda m: bytes([int(m[1], 16)]) if len(m[1]) == 2 else NAMED.get(m[1], m[1]),
                                        string[1:-1].encode('latin-1')))
        elif atom:
            stack[-1].append(atom)
    return stack[0][0]


def number(text):
    return int(text.replace('_', ''), 0)


# ---- Terms ----
#
# Two ways to calculate the same number should lead to the same term, so that
# z3 has less to do. So sums become as wide as the sum that they end up in, and
# limits disappear where a value cannot exceed them.

def term(value, bits):
    return z3.BitVecVal(value, bits) if isinstance(value, int) else value


def constant(value):
    return value.as_long() if z3.is_bv_value(value) else None


BOUNDS = {}


def most(value):
    """The largest unsigned value that a term can have, or a larger one"""
    if value.get_id() not in BOUNDS:
        exact, limit = exact_most(value), (1 << value.size()) - 1
        BOUNDS[value.get_id()] = value, limit if exact is None else min(exact, limit)
    return BOUNDS[value.get_id()][1]


def exact_most(value):
    """The same for the exact result of the last operation, which can be too
    large for the term. None if there is no rule for this operation."""
    kind, parts = value.decl().kind(), value.children()
    if z3.is_bv_value(value):
        return constant(value)
    if kind == z3.Z3_OP_ZERO_EXT:
        return most(parts[0])
    if kind == z3.Z3_OP_CONCAT:
        return functools.reduce(lambda high, part: (high << part.size()) + most(part), parts, 0)
    if kind == z3.Z3_OP_ITE:
        return max(most(parts[1]), most(parts[2]))
    if kind == z3.Z3_OP_BADD:
        return sum(map(most, parts))
    if kind == z3.Z3_OP_BMUL:
        return math.prod(map(most, parts))
    if kind == z3.Z3_OP_BLSHR and z3.is_bv_value(parts[1]):
        return most(parts[0]) >> constant(parts[1])
    return None


SPANS = {}


def span(value):
    """The least and the largest signed value that a term can have, or a wider range"""
    if value.get_id() not in SPANS:
        half = 1 << value.size() - 1
        SPANS[value.get_id()] = value, exact_span(value) if fits(value, True) else (-half, half - 1)
    return SPANS[value.get_id()][1]


def fits(value, signed):
    """Whether a term certainly has the exact result of its last operation, as a
    number with a sign or without one"""
    size = value.size()
    if signed:
        exact = exact_span(value)
        return exact is not None and -1 << size - 1 <= exact[0] and exact[1] < 1 << size - 1
    exact = exact_most(value)
    return exact is not None and exact < 1 << size


def exact_span(value):
    """The range of the exact result of the last operation, which can be too
    large for the term. None if there is no rule for this operation."""
    kind, parts, half = value.decl().kind(), value.children(), 1 << value.size() - 1
    if z3.is_bv_value(value):
        return (value.as_signed_long(),) * 2
    if most(value) < half:
        return 0, most(value)
    if kind == z3.Z3_OP_SIGN_EXT:
        return span(parts[0])
    if kind == z3.Z3_OP_ITE:
        spans = [span(part) for part in parts[1:]]
        return min(low for low, _ in spans), max(high for _, high in spans)
    if kind == z3.Z3_OP_BADD:
        spans = [span(part) for part in parts]
        return sum(low for low, _ in spans), sum(high for _, high in spans)
    if kind == z3.Z3_OP_BSUB:
        (low, high), *spans = map(span, parts)
        return low - sum(high for _, high in spans), high - sum(low for low, _ in spans)
    if kind == z3.Z3_OP_BMUL:
        low, high = 1, 1
        for part in parts:
            ends = [x * y for x in (low, high) for y in span(part)]
            low, high = min(ends), max(ends)
        return low, high
    if kind == z3.Z3_OP_BASHR and z3.is_bv_value(parts[1]):
        return tuple(end >> constant(parts[1]) for end in span(parts[0]))
    if kind == z3.Z3_OP_EXTRACT and value.params()[1] == 0:
        return span(parts[0])
    return None


def lowest(value, bits):
    """The lowest bits of a value"""
    while value.size() > bits and value.decl().kind() in (z3.Z3_OP_CONCAT, z3.Z3_OP_ZERO_EXT, z3.Z3_OP_SIGN_EXT) \
            and value.children()[-1].size() >= bits:
        value = value.children()[-1]
    return value if value.size() == bits else z3.Extract(bits - 1, 0, value)


SPREAD = {z3.Z3_OP_BADD: operator.add, z3.Z3_OP_BMUL: operator.mul, z3.Z3_OP_BSUB: operator.sub}


def extended(value, bits, signed=False):
    """A wider value. Sums and products that certainly fit are taken apart."""
    value = term(value, 8)
    size, kind, parts = value.size(), value.decl().kind(), value.children()
    signed = signed and span(value)[0] < 0
    if kind == z3.Z3_OP_ZERO_EXT:
        return extended(parts[0], bits)
    if signed and kind == z3.Z3_OP_EXTRACT and value.params()[1] == 0 and parts[0].size() == bits and fits(value, True):
        return parts[0]
    if kind in SPREAD and fits(value, signed):
        return functools.reduce(SPREAD[kind], [extended(part, bits, signed) for part in parts])
    return (z3.SignExt if signed else z3.ZeroExt)(bits - size, value)


def byte(value, i):
    """The byte i of a term, from the smallest part that has it"""
    assert 8 * i < value.size()
    kind, parts = value.decl().kind(), value.children()
    if z3.is_bv_value(value):
        return constant(value) >> 8 * i & 255
    if kind == z3.Z3_OP_EXTRACT and value.params()[1] % 8 == 0:
        return byte(parts[0], i + value.params()[1] // 8)
    if kind in (z3.Z3_OP_CONCAT, z3.Z3_OP_ZERO_EXT):
        low = 0
        for part in reversed(parts):
            if (low | part.size()) % 8 == 0 and low <= 8 * i < low + part.size():
                return byte(part, i - low // 8)
            low += part.size()
    return 0 if most(value) < 1 << 8 * i else (value, i)


def split(value, count):
    """The bytes of a value, the lowest one first"""
    if isinstance(value, int):
        return [value >> 8 * i & 255 for i in range(count)]
    return [byte(value, i) for i in range(count)]


def same(a, b):
    """Whether two bytes are equal at first sight"""
    if isinstance(a, int) or isinstance(b, int):
        return isinstance(a, int) and isinstance(b, int) and a == b
    return a[1] == b[1] and a[0].size() == b[0].size() and a[0].eq(b[0])


def run_of(parts):
    """How many bytes come from the same term as the first one, in its order"""
    whole, low = parts[0]
    count = 1
    while count < len(parts) and same(parts[count], (whole, low + count)):
        count += 1
    return count


def join(parts):
    """One value from bytes"""
    if all(isinstance(part, int) for part in parts):
        return sum(part << 8 * i for i, part in enumerate(parts))
    bits, filled = 8 * len(parts), len(parts)
    while isinstance(parts[filled - 1], int) and parts[filled - 1] == 0:
        filled -= 1
    if not isinstance(parts[0], int) and parts[0][1] == 0 and run_of(parts[:filled]) == filled:
        value = parts[0][0]
        if filled == len(parts) or most(value) < 1 << 8 * filled:
            return lowest(value, bits) if value.size() >= bits else extended(value, bits)
    if filled < len(parts):
        return extended(join(parts[:filled]), bits)
    pieces = []
    while parts:
        if isinstance(parts[0], int):
            count = next((i for i, part in enumerate(parts) if not isinstance(part, int)), len(parts))
            pieces.append(z3.BitVecVal(join(parts[:count]), 8 * count))
        else:
            count, (whole, low) = run_of(parts), parts[0]
            pieces.append(whole if whole.size() == 8 * count else z3.Extract(8 * (low + count) - 1, 8 * low, whole))
        parts = parts[count:]
    return pieces[0] if len(pieces) == 1 else z3.Concat(*reversed(pieces))


def clamp(value, bits, signed):
    """Saturate a signed value to a narrower one."""
    low, high = (-1 << bits - 1, (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
    least, largest = span(value)
    if low <= least and largest <= high:
        return lowest(value, bits)
    limits = [z3.BitVecVal(limit, value.size()) for limit in (low, high)]
    limited = z3.If(value < low, limits[0], z3.If(value > high, limits[1], value))
    # The general rules don't see that these conditions limit the value.
    SPANS[limited.get_id()] = limited, (low, high)
    if not signed:
        BOUNDS[limited.get_id()] = limited, high
    return lowest(limited, bits)


def add(a, b):
    return b if constant(a) == 0 else a if constant(b) == 0 else a + b


def multiply(a, b):
    if 0 in (constant(a), constant(b)):
        return z3.BitVecVal(0, a.size())
    return b if constant(a) == 1 else a if constant(b) == 1 else a * b


def saturated(operation, signed):
    """A sum or difference with more bits, then limited"""
    def f(a, b):
        bits = a.size()
        return clamp(operation(extended(a, 2 * bits, signed), extended(b, 2 * bits, signed)), bits, signed)
    return f


def counted(value, first):
    """How many zeros there are in front of the first bit that is set. first:
    whether to start with the lowest bit"""
    bits = value.size()
    result = z3.BitVecVal(bits, bits)
    for i in range(bits)[::-1 if first else 1]:
        at = i if first else bits - 1 - i
        result = z3.If(z3.Extract(i, i, value) == 1, z3.BitVecVal(at, bits), result)
    return result


def ones(value):
    """How many bits are set"""
    return z3.Sum([z3.ZeroExt(value.size() - 1, z3.Extract(i, i, value)) for i in range(value.size())])


def flag(condition, bits):
    return z3.If(condition, z3.BitVecVal(1, bits), z3.BitVecVal(0, bits))


def mask(condition, bits):
    return z3.If(condition, z3.BitVecVal(-1, bits), z3.BitVecVal(0, bits))


def condition_of(part):
    """The condition if a byte comes from mask()"""
    if not isinstance(part, int) and part[0].decl().kind() == z3.Z3_OP_ITE:
        condition, yes, no = part[0].children()
        if constant(no) == 0 and constant(yes) == (1 << yes.size()) - 1:
            return condition
    return None


COMPARE = {
    'eq': lambda a, b: a == b, 'ne': lambda a, b: a != b,
    'lt_s': lambda a, b: a < b, 'lt_u': z3.ULT, 'gt_s': lambda a, b: a > b, 'gt_u': z3.UGT,
    'le_s': lambda a, b: a <= b, 'le_u': z3.ULE, 'ge_s': lambda a, b: a >= b, 'ge_u': z3.UGE,
}
SHIFT = {'shl': lambda a, b: a << b, 'shr_s': lambda a, b: a >> b, 'shr_u': z3.LShR}
BITWISE = {
    'and': lambda a, b: a & b, 'or': lambda a, b: a | b, 'xor': lambda a, b: a ^ b,
    'andnot': lambda a, b: a & ~b, 'not': lambda a: ~a, 'bitselect': lambda a, b, choice: a & choice | b & ~choice,
}
DIVISION = {'div_s': lambda a, b: a / b, 'div_u': z3.UDiv, 'rem_s': z3.SRem, 'rem_u': z3.URem}
NUMBERS = {
    'add': add, 'sub': lambda a, b: a - b, 'mul': multiply, **DIVISION,
    **{name: lambda a, b, shift=shift: shift(a, b & a.size() - 1) for name, shift in SHIFT.items()},
    **{name: lambda a, b, compare=compare: flag(compare(a, b), 32) for name, compare in COMPARE.items()},
    'rotl': z3.RotateLeft, 'rotr': z3.RotateRight, 'eqz': lambda a: flag(a == 0, 32),
    'clz': lambda a: counted(a, False), 'ctz': lambda a: counted(a, True),
    'popcnt': ones,
}
LANES = {
    'add': add, 'sub': lambda a, b: a - b, 'mul': multiply,
    'min_s': lambda a, b: z3.If(a < b, a, b), 'max_s': lambda a, b: z3.If(a > b, a, b),
    'min_u': lambda a, b: z3.If(z3.ULT(a, b), a, b), 'max_u': lambda a, b: z3.If(z3.UGT(a, b), a, b),
    'avgr_u': lambda a, b: lowest(z3.LShR(extended(a, 32) + extended(b, 32) + 1, 1), a.size()),
    'q15mulr_sat_s': lambda a, b: clamp(extended(a, 32, True) * extended(b, 32, True) + 0x4000 >> 15, 16, True),
    'add_sat_s': saturated(operator.add, True), 'add_sat_u': saturated(operator.add, False),
    'sub_sat_s': saturated(operator.sub, True), 'sub_sat_u': saturated(operator.sub, False),
    'neg': lambda a: -a, 'abs': lambda a: z3.If(a < 0, -a, a), 'popcnt': ones,
    **{name: lambda a, b, compare=compare: mask(compare(a, b), a.size()) for name, compare in COMPARE.items()},
}


def applied(f, bits, *values):
    """f of values with the same number of bits, as a number if possible"""
    result = f(*(term(value, bits) for value in values))
    if all(isinstance(value, int) for value in values):
        result = z3.simplify(result)
    return result if constant(result) is None else constant(result)


def lanes(vector, bits):
    size = bits // 8
    return [join(vector[i:i + size]) for i in range(0, 16, size)]


def each(f, bits, *vectors, result=0):
    """f for each lane, or for those of some vectors with the same place"""
    values = [applied(f, bits, *lane) for lane in zip(*(lanes(vector, bits) for vector in vectors))]
    return [part for value in values for part in split(value, (result or bits) // 8)]


# ---- Execution ----

class Branch(Exception):
    def __init__(self, label, value=None):
        self.label, self.value = label, value


class Module:
    """The functions and the static data of a module. The text comes from
    wasm-dis, and the map from the linker."""

    def __init__(self, text, map=''):
        self.functions, self.globals, self.data = {}, {}, {}
        for item in parse(text)[2:]:
            if item[0] == 'func' and len(item) > 1 and isinstance(item[-1], list):
                self.functions[item[1]] = item[2:]
            elif item[0] == 'global':
                self.globals[item[1]] = number(item[3][1])
            elif item[0] == 'data':
                start = next(number(x[1]) for x in item if isinstance(x, list))
                self.data.update(enumerate(item[-1], start))
        # The static data comes first, then the stack, which grows down.
        end = self.globals.get('$__stack_pointer', STACK)
        self.stack = range(end - STACK, end)
        self.constants, self.variables = range(0), {}
        for start, size, name in re.findall(r'^ *([0-9a-f]+) +[0-9a-f]+ +([0-9a-f]+) +(.*)$', map, re.M):
            place = range(int(start, 16), int(start, 16) + int(size, 16))
            if name == '.rodata':
                self.constants = place
            elif match := re.search(r'\(\.(?:rodata|data|bss)\.(.*)\)$', name):
                self.variables[match[1]] = place


class Machine:
    """One run. decisions says where to go at the first branches that depend on
    the data, path collects their conditions, and open has what to try later.

    It also remembers what a proof has to account for: the addresses which got
    something before the run (given), those which the code has read before it
    has written there itself (wanted), and those where it has written."""

    def __init__(self, module, decisions=()):
        self.module, self.functions, self.globals = module, module.functions, dict(module.globals)
        self.decisions, self.path, self.open = list(decisions), [], []
        self.memory, self.given, self.wanted, self.written = {}, set(), set(), set()
        self.margins, self.leftovers = set(), set()
        self.ways, self.used, self.called = set(), set(), set()
        self.local = self.kinds = self.returned = None

    def unknown(self, name, bits):
        return z3.BitVec(name, bits)

    def untouched(self, address):
        """A byte that nothing has written yet. Only constants have a known one."""
        if address in self.module.constants:
            return self.module.data.get(address, 0)  # wasm-opt omits zeros.
        return self.unknown(f'memory {address}', 8), 0

    # What a proof does with the memory, before and after the run

    def write(self, address, values, bits=8):
        """Put inputs there."""
        size = bits // 8
        for i, value in enumerate(values):
            for k, part in enumerate(split(value, size)):
                self.memory[address + i * size + k] = part
        self.given.update(range(address, address + len(values) * size))

    def read(self, address, count, bits=8):
        """Results from there"""
        size = bits // 8
        return [term(join(self.bytes_at(address + size * i, size)), bits) for i in range(count)]

    def margin(self, address, count):
        """The code may read there, but nothing may depend on what it finds."""
        self.margins.update(range(address, address + count))

    def scratch(self, address, count):
        """The code may leave anything there."""
        self.leftovers.update(range(address, address + count))

    # What the code does with it

    def bytes_at(self, address, count):
        for i in range(address, address + count):
            if i not in self.memory:
                self.memory[i] = self.untouched(i)
        return [self.memory[i] for i in range(address, address + count)]

    def place(self, address, offset):
        """Where an instruction reads or writes. This sum has more than 32 bits:
        a large one is outside of the memory."""
        if not isinstance(address, int):
            raise ValueError('the address depends on the data')
        return address + offset

    def fetch(self, address, count):
        if not isinstance(address, int):
            raise ValueError('the address depends on the data')
        self.wanted.update(i for i in range(address, address + count) if i not in self.written)
        return self.bytes_at(address, count)

    def put(self, address, parts):
        if not isinstance(address, int):
            raise ValueError('the address depends on the data')
        for i, part in enumerate(parts, address):
            self.memory[i] = part
            self.written.add(i)

    # Control

    def holds(self, condition):
        """Whether an i32 is not zero"""
        if isinstance(condition, int):
            return condition != 0
        condition = z3.simplify(condition != 0)
        if z3.is_true(condition) or z3.is_false(condition):
            return z3.is_true(condition)
        if len(self.path) == len(self.decisions):
            self.open.append([*self.decisions, False])
            self.decisions.append(True)
        choice = self.decisions[len(self.path)]
        self.path.append(condition if choice else z3.Not(condition))
        return choice

    def call(self, name, *arguments):
        if name not in self.functions:
            raise ValueError(f'nobody knows what {name} does')
        self.called.add(name)
        body, outer = self.functions[name], (self.local, self.kinds)
        self.local, self.kinds = {}, {}
        start = 0
        arguments = list(arguments)
        while start < len(body) and body[start][0] in ('type', 'param', 'result', 'local', 'export'):
            kind, *rest = body[start]
            if kind in ('param', 'local'):
                self.kinds[rest[0]] = rest[1]
                self.local[rest[0]] = arguments.pop(0) if kind == 'param' else [0] * 16 if rest[1] == 'v128' else 0
            start += 1
        try:
            return self.block(body[start:], None)
        except Branch as branch:
            if branch.label is not Branch:
                raise
            return branch.value
        finally:
            self.local, self.kinds = outer

    def block(self, body, label):
        value = None
        try:
            for item in body:
                value = self.value(item)
        except Branch as branch:
            if label is None or branch.label != label:
                raise
            value = branch.value
        return value

    def body(self, item):
        """The label and the instructions of a block, loop or branch of an if"""
        rest = item[1:]
        label = rest.pop(0) if rest and isinstance(rest[0], str) else None
        while rest and rest[0][0] in ('result', 'type'):
            rest.pop(0)
        return label, rest

    def value(self, item):
        name, rest = item[0], item[1:]
        if name == 'local.get':
            return self.local[rest[0]]
        if name in ('local.set', 'local.tee'):
            value = self.local[rest[0]] = self.value(rest[1])
            return value
        if name == 'global.get':
            return self.globals[rest[0]]
        if name == 'global.set':
            self.globals[rest[0]] = self.value(rest[1])
        elif name == 'block':
            label, body = self.body(item)
            return self.block(body, label)
        elif name == 'loop':
            label, body = self.body(item)
            while True:
                try:
                    return self.block(body, None)
                except Branch as branch:
                    if label is None or branch.label != label:
                        raise
        elif name == 'if':
            label, body = self.body(item)
            condition, *ways = body
            choice = self.holds(self.value(condition))
            self.ways.add((id(item), choice))
            way = ways[0] if choice else ways[1] if len(ways) > 1 else ['else']
            return self.block(way[1:], label)
        elif name == 'br':
            raise Branch(rest[0], self.value(rest[1]) if len(rest) > 1 else None)
        elif name == 'br_if':
            value = self.value(rest[1]) if len(rest) > 2 else None
            choice = self.holds(self.value(rest[-1]))
            self.ways.add((id(item), choice))
            if choice:
                raise Branch(rest[0], value)
            return value
        elif name == 'br_table':
            labels = [x for x in rest if isinstance(x, str)]
            index = self.value(rest[-1])
            if not isinstance(index, int):
                raise ValueError('the index of a jump depends on the data')
            label = labels[min(index, len(labels) - 1)]
            self.ways.add((id(item), label))
            raise Branch(label)
        elif name == 'return':
            raise Branch(Branch, self.value(rest[0]) if rest else None)
        elif name == 'call':
            return self.call(rest[0], *map(self.value, rest[1:]))
        elif name == 'drop':
            self.value(rest[0])
        elif name == 'select':
            yes, no, condition = map(self.value, rest[-3:])
            return self.selected(yes, no, condition, item)
        elif name == 'memory.copy':
            to, start, count = map(self.value, rest)
            self.put(to, self.fetch(start, count))
        elif name == 'memory.fill':
            to, value, count = map(self.value, rest)
            self.put(to, split(value, 1) * count)
        elif name != 'nop':
            return self.compute(name, rest)
        return None

    def kind_of(self, item):
        """The type of the value of an instruction"""
        name, *rest = item
        if name in ('local.get', 'local.tee'):
            return self.kinds[rest[0]]
        if name == 'select':
            return self.kind_of(rest[0] if rest[0][0] != 'result' else rest[1])
        if '.' not in name:
            return next(x[1] for x in (self.functions[rest[0]] if name == 'call' else rest) if x[0] == 'result')
        shape, operation = name.split('.')
        if operation in COMPARE and 'x' not in shape or operation in ('eqz', 'any_true', 'all_true', 'bitmask'):
            return 'i32'
        if operation.startswith('extract_lane'):
            return {'i8x16': 'i32', 'i16x8': 'i32'}.get(shape, shape[:3])
        return 'v128' if 'x' in shape else shape

    def selected(self, yes, no, condition, item):
        """One of two values. Without a branch, there are fewer ways."""
        if isinstance(condition, int):
            return yes if condition else no
        condition = z3.simplify(condition != 0)
        if z3.is_true(condition) or z3.is_false(condition):
            return yes if z3.is_true(condition) else no
        choose = lambda a, b, bits: z3.If(condition, term(a, bits), term(b, bits))
        if isinstance(yes, list):
            return [a if same(a, b) else (choose(join([a]), join([b]), 8), 0) for a, b in zip(yes, no)]
        return choose(yes, no, int(self.kind_of(item)[1:]))

    # Numbers and vectors

    def compute(self, name, rest):
        shape, operation = name.split('.')
        self.used.add(name)
        plain = [x for x in rest if isinstance(x, str)]
        bits = int(re.match(r'[iv](\d+)', plain[0] if name == 'v128.const' else shape)[1])
        if operation == 'const':
            values = [number(x) & (1 << bits) - 1 for x in plain[name == 'v128.const':]]
            return [part for value in values for part in split(value, bits // 8)] if shape == 'v128' else values[0]
        offset = sum(number(x[7:]) for x in plain if x.startswith('offset='))
        lane = [number(x) for x in plain if '=' not in x]
        values = [self.value(x) for x in rest if isinstance(x, list)]
        if 'load' in operation:
            return self.load(shape, bits, operation, self.place(values[0], offset), values[1:], lane)
        if 'store' in operation:
            return self.store(shape, bits, operation, self.place(values[0], offset), values[1], lane)
        if shape == 'v128':
            if operation == 'any_true':
                return applied(lambda x: flag(x != 0, 32), 128, join(values[0]))
            return self.bitwise(operation, values)
        if 'x' in shape:
            return self.simd(bits, operation, values, lane)
        if operation in BITWISE:
            return join(self.bitwise(operation, [split(value, bits // 8) for value in values]))
        if operation == 'wrap_i64':
            return applied(lambda x: lowest(x, 32), 64, *values)
        if operation.startswith('extend'):
            size, signed = int(re.search(r'\d+', operation)[0]), operation[-1] == 's'
            return applied(lambda x: extended(lowest(x, size), bits, signed), 32 if operation[6:8] == '_i' else bits, *values)
        if operation in SHIFT and isinstance(values[1], int):
            return join(self.shifted(operation, split(values[0], bits // 8), values[1] % bits))
        if operation in DIVISION and values[1] in (0, (1 << bits) - 1) or operation in DIVISION and not isinstance(values[1], int):
            raise ValueError('nobody knows that this division has a result')
        return applied(NUMBERS[operation], bits, *values)

    def load(self, shape, bits, operation, address, more, lane):
        size, count, kind = re.match(r'load(\d*)(?:x(\d))?_?(\w*)', operation).groups()
        size, count = int(size or bits), int(count or 1)
        parts = self.fetch(address, size * count // 8)
        if shape != 'v128':
            return applied(lambda x: extended(x, bits, kind == 's'), size, join(parts)) if size < bits else join(parts)
        if count > 1:
            values = [join(parts[i:i + size // 8]) for i in range(0, len(parts), size // 8)]
            return [part for value in values
                    for part in split(applied(lambda x: extended(x, 2 * size, kind == 's'), size, value), size // 4)]
        if kind == 'splat':
            return parts * (bits // size)
        if kind == 'lane':
            start = lane[0] * size // 8
            return more[0][:start] + parts + more[0][start + len(parts):]
        return parts + [0] * (16 - len(parts))

    def store(self, shape, bits, operation, address, value, lane):
        size = int(re.match(r'store(\d*)', operation)[1] or bits)
        start = lane[0] * size // 8 if lane else 0
        parts = value if shape == 'v128' else split(value, bits // 8)
        self.put(address, parts[start:start + size // 8])

    def simd(self, bits, name, values, lane):
        a, size, half, signed = values[0], bits // 8, bits // 2, name[-1] == 's'
        if name == 'shuffle':
            return [(values[0] + values[1])[i] for i in lane]
        if name == 'swizzle':
            if not all(isinstance(i, int) for i in values[1]):
                raise ValueError('the choice of bytes depends on the data')
            return [a[i] if i < 16 else 0 for i in values[1]]
        if name == 'splat':
            return split(a, size) * (16 // size)
        if name == 'all_true':
            return applied(lambda *x: flag(z3.And(*(value != 0 for value in x)), 32), bits, *lanes(a, bits))
        if name == 'bitmask':
            highest = lambda *x: z3.Concat(*(z3.Extract(bits - 1, bits - 1, value) for value in reversed(x)))
            return applied(lambda *x: z3.ZeroExt(32 - len(x), highest(*x)), bits, *lanes(a, bits))
        if name.startswith('extract_lane'):
            value = lanes(a, bits)[lane[0]]
            return applied(lambda x: extended(x, 32, signed), bits, value) if bits < 32 else value
        if name == 'replace_lane':
            start = lane[0] * size
            return a[:start] + split(values[1], size) + a[start + size:]
        if name in SHIFT:
            if not isinstance(values[1], int):
                raise ValueError('the size of a shift depends on the data')
            return [part for i in range(0, 16, size) for part in self.shifted(name, a[i:i + size], values[1] % bits)]
        if name.startswith('narrow'):
            return [part for value in values for part in each(lambda x: clamp(x, bits, signed), 2 * bits, value, result=bits)]
        if name.startswith(('extend', 'extmul', 'extadd', 'dot')):
            both = [each(lambda x: extended(x, bits, signed), half, value, result=bits) for value in values]
            if '_low_' in name or '_high_' in name:
                both = [value[:16] if '_low_' in name else value[16:] for value in both]
                return both[0] if name.startswith('extend') else each(multiply, bits, *both)
            if name.startswith('dot'):
                both = [each(multiply, bits, *(value[i:i + 16] for value in both)) for i in (0, 16)]
                both = [both[0] + both[1]]
            sums = [join(both[0][i:i + size]) for i in range(0, 32, size)]
            return [part for x, y in zip(sums[::2], sums[1::2]) for part in split(applied(add, bits, x, y), size)]
        return each(LANES[name], bits, *values)

    def shifted(self, name, parts, count):
        """One lane. If it has several terms, a shift by whole bytes moves them."""
        if count % 8 == 0 and (isinstance(parts[0], int) or run_of(parts) < len(parts)):
            kept = parts[:len(parts) - count // 8] if name == 'shl' else parts[count // 8:]
            if name == 'shr_s':
                return split(applied(lambda x: extended(x, 8 * len(parts), True), 8 * len(kept), join(kept)), len(parts)) \
                    if count else parts
            return [0] * (count // 8) + kept if name == 'shl' else kept + [0] * (count // 8)
        return split(applied(lambda x: SHIFT[name](x, z3.BitVecVal(count, x.size())), 8 * len(parts), join(parts)), len(parts))

    def bitwise(self, name, values):
        """Byte by byte. Those that are kept or cleared stay what they are."""
        result = []
        for parts in zip(*values):
            choice = parts[-1]
            if name == 'and' and 0 in parts or name == 'andnot' and choice == 255:
                result.append(0)
            elif name == 'and' and 255 in parts:
                result.append(parts[parts[0] == 255])
            elif name in ('or', 'xor') and 0 in parts:
                result.append(parts[parts[0] == 0])
            elif name == 'bitselect' and (choice in (0, 255) or same(parts[0], parts[1])):
                result.append(parts[choice == 0])
            elif name == 'bitselect' and condition_of(choice) is not None:
                yes, no = (term(join([part]), 8) for part in parts[:2])
                result.append((z3.If(condition_of(choice), yes, no), 0))
            else:
                result += split(applied(BITWISE[name], 8, *(join([part]) for part in parts)), 1)
        return result


def run(module, name, prepare, kind=Machine):
    """All ways through a function: prepare(machine) fills the memory and
    returns the arguments. Yields each machine after its run."""
    todo = [[]]
    while todo:
        machine = kind(module, todo.pop())
        arguments = prepare(machine)
        machine.returned = machine.call(f'${name}', *arguments)
        todo += machine.open
        yield machine
