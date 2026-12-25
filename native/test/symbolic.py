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
import struct
import z3

TOKEN = re.compile(r';;[^\n]*|([()])|("(?:[^"\\]|\\.)*")|([^\s()";]+)')
ESCAPE = re.compile(rb'\\([0-9a-f]{2}|.)', re.S)
NAMED = {b't': b'\t', b'n': b'\n', b'r': b'\r'}
STACK = 65536  # emcc's default
MOST_ROUNDS = 1 << 18  # of all loops in one run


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
    if kind == z3.Z3_OP_BUDIV and constant(parts[1]):
        return most(parts[0]) // constant(parts[1])
    if kind == z3.Z3_OP_BSHL and z3.is_bv_value(parts[1]):
        return most(parts[0]) << min(constant(parts[1]), value.size())
    if kind == z3.Z3_OP_BAND:
        return min(map(most, parts))
    if kind == z3.Z3_OP_EXTRACT and value.params()[1] == 0:
        return most(parts[0])
    return None


FLOORS = {}


def least(value):
    """The smallest unsigned value that a term can have, or a smaller one"""
    if value.get_id() not in FLOORS:
        FLOORS[value.get_id()] = value, exact_least(value) if fits(value, False) else 0
    return FLOORS[value.get_id()][1]


def exact_least(value):
    kind, parts = value.decl().kind(), value.children()
    if z3.is_bv_value(value):
        return constant(value)
    if kind == z3.Z3_OP_CONCAT:
        return functools.reduce(lambda high, part: (high << part.size()) + least(part), parts, 0)
    if kind == z3.Z3_OP_ITE:
        return min(least(parts[1]), least(parts[2]))
    if kind == z3.Z3_OP_BADD:
        return sum(map(least, parts))
    if kind in (z3.Z3_OP_ZERO_EXT, z3.Z3_OP_EXTRACT):  # The result fits, so nothing is above the bits.
        return least(parts[0]) if kind == z3.Z3_OP_ZERO_EXT or value.params()[1] == 0 else 0
    return 0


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
    if kind == z3.Z3_OP_CONCAT:
        low, high = span(parts[0])
        for part in parts[1:]:
            low, high = low << part.size(), (high << part.size()) + most(part)
        return low, high
    if kind == z3.Z3_OP_ITE:
        spans = [span(part) for part in parts[1:]]
        return min(low for low, _ in spans), max(high for _, high in spans)
    if kind == z3.Z3_OP_BADD:
        spans = [span(part) for part in parts]
        return sum(low for low, _ in spans), sum(high for _, high in spans)
    if kind == z3.Z3_OP_BSUB:
        (low, high), *spans = map(span, parts)
        return low - sum(high for _, high in spans), high - sum(low for low, _ in spans)
    if kind == z3.Z3_OP_BNEG:
        low, high = span(parts[0])
        return -high, -low
    if kind == z3.Z3_OP_BMUL:
        low, high = 1, 1
        for part in parts:
            ends = [x * y for x in (low, high) for y in span(part)]
            low, high = min(ends), max(ends)
        is_square = len(parts) == 2 and parts[0].eq(parts[1])
        return max(low, 0) if is_square else low, high
    if kind == z3.Z3_OP_BSHL and z3.is_bv_value(parts[1]):
        return tuple(end << min(constant(parts[1]), value.size()) for end in span(parts[0]))
    if kind == z3.Z3_OP_BASHR and z3.is_bv_value(parts[1]):
        return tuple(end >> constant(parts[1]) for end in span(parts[0]))
    if kind == z3.Z3_OP_BSDIV and 0 < (constant(parts[1]) or 0) < half:
        return tuple(end // constant(parts[1]) if end >= 0 else -(-end // constant(parts[1])) for end in span(parts[0]))
    if kind == z3.Z3_OP_EXTRACT and value.params()[1] == 0:
        return span(parts[0])
    return None


def settable(value):
    """The bits that can be 1, or more"""
    found = known_bits(value, settable, operator.or_)
    return (1 << most(value).bit_length()) - 1 if found is None else found


def always_set(value):
    """The bits that are 1 whatever the inputs are, or fewer"""
    return known_bits(value, always_set, operator.and_) or 0


def known_bits(value, bits, either):
    """Those of one kind, if the bits of the parts show them"""
    kind, parts, all = value.decl().kind(), value.children(), (1 << value.size()) - 1
    if z3.is_bv_value(value):
        return constant(value)
    if kind == z3.Z3_OP_ZERO_EXT:
        return bits(parts[0])
    if kind == z3.Z3_OP_CONCAT:
        return functools.reduce(lambda high, part: high << part.size() | bits(part), parts, 0)
    if kind == z3.Z3_OP_BAND:
        return functools.reduce(operator.and_, map(bits, parts))
    if kind == z3.Z3_OP_BOR:
        return functools.reduce(operator.or_, map(bits, parts))
    if kind == z3.Z3_OP_ITE:
        return either(bits(parts[1]), bits(parts[2]))
    if kind == z3.Z3_OP_EXTRACT:
        return bits(parts[0]) >> value.params()[1] & all
    if kind == z3.Z3_OP_BSHL and z3.is_bv_value(parts[1]):
        return bits(parts[0]) << min(constant(parts[1]), value.size()) & all
    if kind == z3.Z3_OP_BLSHR and z3.is_bv_value(parts[1]):
        return bits(parts[0]) >> constant(parts[1])
    return None


def lowest(value, bits):
    """The lowest bits of a value"""
    while value.size() > bits and value.decl().kind() in (z3.Z3_OP_CONCAT, z3.Z3_OP_ZERO_EXT, z3.Z3_OP_SIGN_EXT) \
            and value.children()[-1].size() >= bits:
        value = value.children()[-1]
    return value if value.size() == bits else z3.Extract(bits - 1, 0, value)


def sums_in(value):
    """The sums in a term which are not a part of another one"""
    if value.decl().kind() == z3.Z3_OP_BADD:
        return [value]
    return [x for part in value.children() for x in sums_in(part)]


SPREAD = {z3.Z3_OP_BADD: operator.add, z3.Z3_OP_BMUL: operator.mul, z3.Z3_OP_BSUB: operator.sub}


def extended(value, bits, signed=False):
    """A wider value. Sums and products that certainly fit are taken apart."""
    value = term(value, 8)
    size, kind, parts = value.size(), value.decl().kind(), value.children()
    signed = signed and span(value)[0] < 0
    if kind == z3.Z3_OP_ZERO_EXT:
        return extended(parts[0], bits)
    if kind == z3.Z3_OP_EXTRACT and value.params()[1] == 0 and fits(value, signed):
        return lowest(parts[0], bits) if parts[0].size() >= bits else extended(parts[0], bits, signed)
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
    if kind in (z3.Z3_OP_BSHL, z3.Z3_OP_BLSHR) and (count := constant(parts[1])) is not None and count % 8 == 0:
        place = i + (count if kind == z3.Z3_OP_BLSHR else -count) // 8
        return byte(parts[0], place) if 0 <= place < value.size() // 8 else 0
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


def common_run(values):
    """How many bytes come from the start of a single term in each value, or 1"""
    [count, *others] = {1 if isinstance(parts[0], int) or parts[0][1] else run_of(parts) for parts in values}
    return 1 if others else count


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
    smallest, largest = span(value)
    if low <= smallest and largest <= high:
        return lowest(value, bits)
    limits = [z3.BitVecVal(limit, value.size()) for limit in (low, high)]
    limited = z3.If(value < low, limits[0], z3.If(value > high, limits[1], value))
    # The general rules don't see that these conditions limit the value.
    SPANS[limited.get_id()] = limited, (low, high)
    if not signed:
        BOUNDS[limited.get_id()] = limited, high
        FLOORS[limited.get_id()] = limited, min(max(smallest, least(value)), high)
    return lowest(limited, bits)


def one_of(value, end, a, b):
    """The smaller or the larger one of two numbers with signs"""
    # The general rules only know that it is one of them.
    SPANS[value.get_id()] = value, tuple(map(end, span(a), span(b)))
    return value


def absolute(a):
    """A number without its sign. Only the lowest one keeps it."""
    result, (low, high) = z3.If(a < 0, -a, a), span(a)
    if low > -1 << a.size() - 1:
        # The general rules don't see that the condition limits the value.
        SPANS[result.get_id()] = result, (max(low, 0), max(-low, high))
        BOUNDS[result.get_id()] = result, max(-low, high)
    return result


def ordered(a, b):
    """The same order for the same kinds of terms, so that equal results look
    like that. Names don't matter: all pixels have to look the same."""
    return sorted((a, b), key=lambda x: (z3.is_bv_value(x), x.decl().kind()))


def add(a, b):
    a, b = ordered(a, b)
    return a if constant(b) == 0 else a + b


def subtract(a, b):
    """With all bits of the sign, (a ^ b) - b is a or -a."""
    if a.decl().kind() == z3.Z3_OP_BXOR and b.decl().kind() == z3.Z3_OP_BASHR and constant(b.arg(1)) == b.size() - 1:
        others = [part for part in a.children() if not part.eq(b)]
        if len(others) == a.num_args() - 1 == 1:
            return z3.If(b.arg(0) < 0, -others[0], others[0])
    return a - b


def multiply(a, b):
    a, b = ordered(a, b)
    return b if constant(b) == 0 else a if constant(b) == 1 else a * b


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


def zero(parts, answer=True):
    """Whether these bytes are zero, or else the opposite answer. The condition
    is only about those that can be something else."""
    parts = [part for part in parts if part != 0]
    if not parts or any(isinstance(part, int) for part in parts):
        return z3.BoolVal((not parts) == answer)
    return join(parts) == 0 if answer else join(parts) != 0


def equal(a, b, answer=True):
    """Whether a == b, or else the opposite answer"""
    if constant(b) == 0:
        return z3.BoolVal(not answer) if least(a) else zero(split(a, a.size() // 8), answer)
    if least(a) > most(b) or least(b) > most(a):
        return z3.BoolVal(not answer)
    return a == b if answer else a != b


def larger(a, b):
    """a > b for numbers without a sign. Often, only the highest bytes matter."""
    limit = constant(b) or 0
    count, rest = divmod(limit.bit_length(), 8)
    if count and rest == 0 and limit & limit + 1 == 0:
        return zero(split(a, a.size() // 8)[count:], False)
    return z3.BoolVal(True) if least(a) > most(b) else z3.BoolVal(False) if most(a) <= least(b) else z3.UGT(a, b)


def at_least(a, b):
    return z3.BoolVal(True) if least(a) >= most(b) else z3.BoolVal(False) if most(a) < least(b) else z3.UGE(a, b)


def ones(value):
    """How many bits are set"""
    return z3.Sum([z3.ZeroExt(value.size() - 1, z3.Extract(i, i, value)) for i in range(value.size())])


def flag(condition, bits, yes=1):
    if z3.is_true(condition) or z3.is_false(condition):
        return z3.BitVecVal(yes if z3.is_true(condition) else 0, bits)
    return z3.If(condition, z3.BitVecVal(yes, bits), z3.BitVecVal(0, bits))


def mask(condition, bits):
    return flag(condition, bits, -1)


def truth(value):
    """Whether a number is not zero. For flag(), this is its condition."""
    if value.decl().kind() == z3.Z3_OP_ITE and constant(value.arg(2)) == 0 and constant(value.arg(1)):
        return value.arg(0)
    return value != 0


def decided(value):
    """Whether a number is not zero, if this is the same for all inputs. Otherwise None"""
    if isinstance(value, int):
        return value != 0
    known = z3.simplify(truth(value))
    return z3.is_true(known) if z3.is_true(known) or z3.is_false(known) else None


def condition_of(part):
    """The condition if a byte comes from mask()"""
    if not isinstance(part, int) and part[0].decl().kind() == z3.Z3_OP_ITE:
        condition, yes, no = part[0].children()
        if constant(no) == 0 and constant(yes) == (1 << yes.size()) - 1:
            return condition
    return None


# ---- Floats ----
#
# A float is its 32 bits, like in memory and in vectors. What they mean is
# known if a calculation has made them. z3 rounds like IEEE 754 says.

SINGLE, NEAREST = z3.Float32(), z3.RNE()
REALS = {}


def real(bits):
    """The number that these bits mean"""
    if isinstance(bits, int):
        return z3.simplify(z3.fpBVToFP(z3.BitVecVal(bits, 32), SINGLE))
    if bits.get_id() not in REALS:
        raise ValueError('nobody knows which float this is')
    return REALS[bits.get_id()][1]


def bits_of(x, inputs=()):
    """The bits of what was calculated from these inputs. If it is not a number,
    the specification leaves its sign open. No calculation here has others."""
    if inputs and all(map(z3.is_fp_value, inputs)):
        x = z3.simplify(x)
        if not x.isNaN():
            return constant(z3.simplify(z3.fpToIEEEBV(x)))
    result = z3.fpToIEEEBV(x)
    if inputs:
        none = z3.Concat(z3.FreshConst(z3.BitVecSort(1), 'sign'), z3.BitVecVal(0x7fc00000, 31))
        result = z3.If(z3.fpIsNaN(x), none, result)
    REALS[result.get_id()] = result, x
    return result


def float_number(text):
    """The bits of a constant"""
    sign, text = (1 << 31 if text[0] == '-' else 0), text.lstrip('+-')
    if text.startswith('nan'):
        return sign | 0x7f800000 | (int(text[4:], 0) if ':' in text else 1 << 22)
    return sign | struct.unpack('<I', struct.pack('<f', float.fromhex(text) if text.startswith('0x') else float(text)))[0]


FLOATS = {
    'add': lambda a, b: z3.fpAdd(NEAREST, a, b), 'sub': lambda a, b: z3.fpSub(NEAREST, a, b),
    'mul': lambda a, b: z3.fpMul(NEAREST, a, b), 'div': lambda a, b: z3.fpDiv(NEAREST, a, b),
    'sqrt': lambda a: z3.fpSqrt(NEAREST, a), 'neg': z3.fpNeg, 'abs': z3.fpAbs,
    'pmin': lambda a, b: z3.If(z3.fpLT(b, a), b, a), 'pmax': lambda a, b: z3.If(z3.fpLT(a, b), b, a),
}
COMPARE_FLOATS = {'eq': z3.fpEQ, 'ne': z3.fpNEQ, 'lt': z3.fpLT, 'gt': z3.fpGT, 'le': z3.fpLEQ, 'ge': z3.fpGEQ}
# The same for numbers, which is faster. A double has more than twice as many
# bits as a float, so rounding once more changes nothing.
FAST = {
    'add': operator.add, 'sub': operator.sub, 'mul': operator.mul, 'div': operator.truediv, 'neg': operator.neg, 'abs': abs,
    'pmin': lambda a, b: b if b < a else a, 'pmax': lambda a, b: b if a < b else a,
}


def number_of(bits):
    return struct.unpack('<f', struct.pack('<I', bits))[0]


def fast(name, *values):
    """The bits of a result that is a finite number, or None"""
    try:
        if name.startswith('convert_i32'):
            result = values[0] - (values[0] >> 31 << 32 if name[-1] == 's' else 0)
        else:
            result = FAST[name](*map(number_of, values))
        bits = struct.unpack('<I', struct.pack('<f', result))[0]
    except (KeyError, OverflowError, ZeroDivisionError):
        return None
    return bits if math.isfinite(number_of(bits)) else None


def calculate(name, *values, vector):
    """One float instruction, or one lane of it"""
    if all(isinstance(value, int) for value in values) and (found := fast(name, *values)) is not None:
        return found
    if name.startswith('convert_i32'):
        convert = z3.fpSignedToFP if name[-1] == 's' else z3.fpUnsignedToFP
        result = convert(NEAREST, term(values[0], 32), SINGLE)
        return constant(z3.simplify(z3.fpToIEEEBV(result))) if isinstance(values[0], int) else bits_of(result)
    if name in COMPARE_FLOATS:
        if all(isinstance(value, int) for value in values):
            return getattr(operator, name)(*map(number_of, values)) * ((1 << 32) - 1 if vector else 1)
        return (mask if vector else flag)(COMPARE_FLOATS[name](*map(real, values)), 32)
    values = [*map(real, values)]
    return bits_of(FLOATS[name](*values), values)


def truncated(bits, signed):
    """A float without its fraction, or the nearest number that an i32 can have.
    What is not a number becomes zero."""
    low, high = (-1 << 31, (1 << 31) - 1) if signed else (0, (1 << 32) - 1)
    if isinstance(bits, int):
        x = number_of(bits)
        return 0 if math.isnan(x) else int(min(max(x, low), high)) & (1 << 32) - 1
    x = real(bits)
    result = (z3.fpToSBV if signed else z3.fpToUBV)(z3.RTZ(), x, z3.BitVecSort(32))
    result = z3.If(z3.fpGEQ(x, z3.FPVal(high + 1, SINGLE)), z3.BitVecVal(high, 32), result)
    result = z3.If(z3.fpLT(x, z3.FPVal(low, SINGLE)), z3.BitVecVal(low, 32), result)
    return z3.If(z3.fpIsNaN(x), z3.BitVecVal(0, 32), result)


COMPARE = {
    'eq': equal, 'ne': lambda a, b: equal(a, b, False),
    'lt_s': lambda a, b: a < b, 'lt_u': lambda a, b: larger(b, a), 'gt_s': lambda a, b: a > b, 'gt_u': larger,
    'le_s': lambda a, b: a <= b, 'le_u': lambda a, b: at_least(b, a), 'ge_s': lambda a, b: a >= b, 'ge_u': at_least,
}
SHIFT = {'shl': lambda a, b: a << b, 'shr_s': lambda a, b: a >> b, 'shr_u': z3.LShR}
BITWISE = {
    **{name: lambda a, b, f=f: f(*ordered(a, b)) for name, f in (('and', operator.and_), ('or', operator.or_), ('xor', operator.xor))},
    'andnot': lambda a, b: a & ~b, 'not': lambda a: ~a, 'bitselect': lambda a, b, choice: a & choice | b & ~choice,
}
DIVISION = {
    'div_s': lambda a, b: a if constant(b) == 1 else a / b, 'div_u': lambda a, b: a if constant(b) == 1 else z3.UDiv(a, b),
    'rem_s': z3.SRem, 'rem_u': z3.URem,
}
NUMBERS = {
    'add': add, 'sub': subtract, 'mul': multiply, **DIVISION,
    **{name: lambda a, b, shift=shift: shift(a, b & a.size() - 1) for name, shift in SHIFT.items()},
    **{name: lambda a, b, compare=compare: flag(compare(a, b), 32) for name, compare in COMPARE.items()},
    'rotl': z3.RotateLeft, 'rotr': z3.RotateRight, 'eqz': lambda a: flag(z3.Not(truth(a)), 32),
    'clz': lambda a: counted(a, False), 'ctz': lambda a: counted(a, True),
    'popcnt': ones,
}
LANES = {
    'add': add, 'sub': subtract, 'mul': multiply,
    'min_s': lambda a, b: one_of(z3.If(a < b, a, b), min, a, b), 'max_s': lambda a, b: one_of(z3.If(a > b, a, b), max, a, b),
    'min_u': lambda a, b: z3.If(z3.ULT(a, b), a, b), 'max_u': lambda a, b: z3.If(z3.UGT(a, b), a, b),
    'avgr_u': lambda a, b: lowest(z3.LShR(add(extended(a, 32), extended(b, 32)) + 1, 1), a.size()),
    'q15mulr_sat_s': lambda a, b: clamp(multiply(extended(a, 32, True), extended(b, 32, True)) + 0x4000 >> 15, 16, True),
    'add_sat_s': saturated(add, True), 'add_sat_u': saturated(add, False),
    'sub_sat_s': saturated(operator.sub, True), 'sub_sat_u': saturated(operator.sub, False),
    'neg': lambda a: -a, 'abs': absolute, 'popcnt': ones,
    **{name: lambda a, b, compare=compare: mask(compare(a, b), a.size()) for name, compare in COMPARE.items()},
}


def applied(f, bits, *values):
    """f of values with the same number of bits, as a number if possible"""
    result = f(*(term(value, bits) for value in values))
    if all(isinstance(value, int) for value in values):
        return constant(z3.simplify(result))
    low, high = span(result)
    return low & (1 << result.size()) - 1 if low == high else result


def free(bits):
    """What a CPU may choose. Every lane of every execution gets a new one, so a
    proof only succeeds if nothing depends on it."""
    return z3.FreshConst(z3.BitVecSort(bits), 'free')


def where(condition, value):
    """The result of a relaxed instruction, whose specification only says what it
    is under this condition"""
    condition = z3.simplify(condition)
    return value if z3.is_true(condition) else z3.If(condition, value, free(value.size()))


def relaxed_product(a, b):
    """It may overflow for the lowest number times itself."""
    value = LANES['q15mulr_sat_s'](a, b)
    return value if max(span(a)[0], span(b)[0]) > -32768 else where(z3.Or(a != -32768, b != -32768), value)


def relaxed_choice(a, b, choice):
    """All bits of a lane have to choose the same."""
    if condition_of((choice, 0)) is not None:
        return z3.If(condition_of((choice, 0)), a, b)
    return where(z3.Or(choice == 0, choice == -1), z3.If(choice == 0, b, a))


def relaxed_dot(a, b):
    """The sum of two products of bytes. Those of b may count with a sign or
    without one if they have more than seven bits."""
    products = [multiply(extended(term(join([x]), 8), 16, True), extended(term(join([y]), 8), 16)) for x, y in zip(split(a, 2), split(b, 2))]
    return where((b & (settable(b) & 0x8080)) == 0, add(*products))


def relaxed_truncated(bits):
    """The number has to fit."""
    x, value = real(bits), term(truncated(bits, True), 32)
    fine = z3.And(z3.fpGEQ(x, z3.FPVal(-1 << 31, SINGLE)), z3.fpLT(x, z3.FPVal(1 << 31, SINGLE)))
    # Later, the solver doesn't know anymore where a float is from.
    solver = z3.SolverFor('QF_BVFP')
    solver.set('rlimit', 1_000_000)
    solver.add(z3.Not(fine))
    return value if solver.check() == z3.unsat else where(fine, value)


RELAXED = {'relaxed_q15mulr_s': relaxed_product, 'relaxed_laneselect': relaxed_choice, 'relaxed_dot_i8x16_i7x16_s': relaxed_dot}


def lanes(vector, bits):
    size = bits // 8
    return [join(vector[i:i + size]) for i in range(0, 16, size)]


def each(f, bits, *vectors, result=0):
    """f for each lane, or for those of some vectors with the same place"""
    values = [applied(f, bits, *lane) for lane in zip(*(lanes(vector, bits) for vector in vectors))]
    return [part for value in values for part in split(value, (result or bits) // 8)]


# ---- Execution ----

@functools.cache
def map_bytes(f, count):
    return [f(i) & 255 for i in range(count)]


class Branch(Exception):
    def __init__(self, label, value=None):
        self.label, self.value = label, value


class Module:
    """The functions and the static data of a module. The text comes from
    wasm-dis, and the map from the linker."""

    def __init__(self, text, map=''):
        self.functions, self.globals, self.data, self.table = {}, {}, {}, {}
        for item in parse(text)[2:]:
            if item[0] == 'func' and len(item) > 1 and isinstance(item[-1], list):
                self.functions[item[1]] = item[2:]
            elif item[0] == 'global':
                self.globals[item[1]] = number(item[3][1])
            elif item[0] in ('data', 'elem'):
                [start] = [number(x[1]) for x in item if isinstance(x, list)]
                if item[0] == 'data':
                    self.data.update(enumerate(item[-1], start))
                else:
                    # The functions that pointers can mean
                    self.table.update(enumerate((x for x in item[2:] if isinstance(x, str) and x[0] == '$'), start))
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


def only_calculates(item):
    """Whether an instruction only changes variables, with all that is in it"""
    name, *rest = item
    return (name in ('then', 'else', 'select', 'drop', 'local.get', 'local.set', 'local.tee') or
            re.fullmatch('[ivf]\\d+(x\\d+)?\\.(?!store)\\w+', name) is not None) and all(only_calculates(x) for x in rest if isinstance(x, list))


class Machine:
    """One run. decisions says where to go at the first branches that depend on
    the data, path collects their conditions, taken has them in a simple form,
    and open has what to try later.

    It also remembers what a proof has to account for: the addresses which got
    something before the run (given), those which the code has read before it
    has written there itself (wanted), and those where it has written. A proof
    can assume something about the inputs: conditions for z3 (assumed), and sums
    for reals.py (assumptions). choose() then returns numbers for some of them.

    tables has large tables whose content is a function of the index, each with
    its address, its size and this function.

    replaced has what to call instead of some functions, for those whose results
    have nothing to do with what is proven. If joined is true, both ways of an
    if that only sets variables are one, as if it was a select. This is for
    functions with many ways, but then the examples may miss some of them."""

    def __init__(self, module, decisions=()):
        self.module, self.functions, self.globals = module, module.functions, dict(module.globals)
        self.decisions, self.path, self.taken, self.open = list(decisions), [], [], []
        self.memory, self.given, self.wanted, self.written = {}, set(), set(), set()
        self.margins, self.leftovers = set(), set()
        self.assumed, self.assumptions, self.choose = [], [], None
        self.replaced, self.is_real, self.joined, self.tables = {}, True, False, []
        self.ways, self.used, self.rounds = set(), set(), 0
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

    def table(self, address, count, f):
        """A table of bytes with f(i) at each place i. f takes numbers and terms. If
        the code only copies bytes from it, a few functions show which ones."""
        self.write(address, map_bytes(f, count))
        self.tables.append((address, count, f))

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
        if isinstance(address, int):
            return address + offset
        known = constant(z3.simplify(address))
        return z3.ZeroExt(32, address) + offset if known is None else known + offset

    def fetch(self, address, count):
        if not isinstance(address, int):
            return self.look_up(address, count)
        self.wanted.update(i for i in range(address, address + count) if i not in self.written)
        return self.bytes_at(address, count)

    def look_up(self, address, count):
        """The content of a table. Its index depends on the data."""
        start, index = 0, []
        todo = [address]
        while todo:
            part = todo.pop()
            if z3.is_bv_value(part):
                start += constant(part)
            elif part.decl().kind() in (z3.Z3_OP_BADD, z3.Z3_OP_ZERO_EXT) and fits(part, False):
                todo += part.children()
            else:
                index.append(part)
        for place, size, f in self.tables:
            if start == place and count == 1 and sum(map(most, index)) < size and self.written.isdisjoint(range(place, place + size)):
                self.wanted.update(range(place, place + size))
                return split(lowest(f(z3.Sum([extended(part, 32) for part in index])), 8), 1)
        bits, first = (1 << sum(map(most, index)).bit_length()) - 1, 0
        if len(index) == 1:
            first = always_set(index[0])
            bits = settable(index[0]) & ~first
        if bits.bit_count() > 8:
            raise ValueError(f'the address depends on the data and can have {2 ** bits.bit_count()} values')
        # All combinations of these bits, the largest one first
        places = [bits]
        while places[-1]:
            places.append(places[-1] - 1 & bits)
        solver = z3.SolverFor('QF_BVFP')
        solver.add(self.condition())
        if solver.check(*(address != start + first + place for place in places)) != z3.unsat:
            raise ValueError('the address depends on the data and can have more values than expected')
        value = None
        for place in places:
            at = range(start + first + place, start + first + place + count)
            # Only ask about places where there is nothing to read.
            if self.strange(at) - self.written and solver.check(address == at.start) == z3.unsat:
                continue
            found = term(join(self.fetch(at.start, count)), 8 * count)
            # If it's none of the others, it's the first one.
            value = found if value is None else z3.If(index[0] == first + place if len(index) == 1 else address == at.start, found, value)
        # Without any place, nothing can lead here.
        return [0] * count if value is None else split(value, count)

    def strange(self, addresses):
        """Those which are neither inputs nor constants"""
        return set(addresses).difference(self.given, self.margins, self.module.constants)

    def put(self, address, parts):
        if not isinstance(address, int):
            raise ValueError(f'the address depends on the data: {' '.join(str(address).split())[:1500]}')
        for i, part in enumerate(parts, address):
            self.memory[i] = part
            self.written.add(i)

    # Control

    def condition(self):
        """What is true for all inputs that lead here. The first part is what a
        proof assumes, the other one comes from branches."""
        return z3.And(z3.And(*self.assumed), *self.path)

    def excluded(self, condition):
        """Whether this contradicts what a proof assumes, if that is easy to see"""
        if not self.assumed:
            return False
        assumed = z3.And(*self.assumed)
        solver = z3.SolverFor('QF_BVFP')
        solver.set('rlimit', 100_000)
        # If no value of a sum is possible, its parts don't matter.
        solver.add(z3.substitute(z3.And(assumed, condition), *((x, z3.FreshConst(x.sort())) for x in sums_in(assumed))))
        return solver.check() == z3.unsat

    def holds(self, condition):
        """Whether an i32 is not zero"""
        if isinstance(condition, int):
            return condition != 0
        condition = truth(condition)
        known = z3.simplify(condition)
        if z3.is_true(known) or z3.is_false(known):
            return z3.is_true(known)
        opposite = z3.simplify(z3.Not(condition))
        for before in self.taken:
            if before.eq(known) or before.eq(opposite):  # the same question again
                return before.eq(known)
        if len(self.path) == len(self.decisions):
            self.open.append([*self.decisions, False])
            self.decisions.append(True)
        choice = self.decisions[len(self.path)]
        self.path.append(condition if choice else z3.Not(condition))
        self.taken.append(known if choice else opposite)
        return choice

    def call(self, name, *arguments):
        if name not in self.functions:
            raise ValueError(f'nobody knows what {name} does')
        if name[1:] in self.replaced:
            self.is_real = False
            result = self.replaced[name[1:]](*arguments)
            return result if any(item[0] == 'result' for item in self.functions[name]) else None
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
                self.rounds += 1
                if self.rounds > MOST_ROUNDS:
                    raise ValueError('a loop has no end')
                try:
                    return self.block(body, None)
                except Branch as branch:
                    if label is None or branch.label != label:
                        raise
        elif name == 'if':
            label, body = self.body(item)
            condition, *ways = body
            condition = self.value(condition)
            if self.joined and decided(condition) is None and all(map(only_calculates, ways)):
                return self.join_ways(condition, ways, item)
            choice = self.holds(condition)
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
        elif name == 'call_indirect':
            *arguments, index = [self.value(x) for x in rest if isinstance(x, list) and x[0] != 'type']
            if not isinstance(index, int) or index not in self.module.table:
                raise ValueError('nobody knows which function a pointer means')
            return self.call(self.module.table[index], *arguments)
        elif name == 'drop':
            self.value(rest[0])
        elif name == 'select':
            yes, no, condition = map(self.value, rest[-3:])
            return self.selected(yes, no, condition, self.kind_of(item))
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
        if (operation in COMPARE or operation in COMPARE_FLOATS) and 'x' not in shape or operation in ('eqz', 'any_true', 'all_true', 'bitmask'):
            return 'i32'
        if operation.startswith('extract_lane'):
            return {'i8x16': 'i32', 'i16x8': 'i32'}.get(shape, shape[:3])
        return 'v128' if 'x' in shape else shape

    def selected(self, yes, no, condition, kind):
        """One of two values of this type. Without a branch, there are fewer ways."""
        choice = True if isinstance(yes, int) and yes == no else decided(condition)
        if choice is not None:
            return yes if choice else no
        condition = truth(condition)
        choose = lambda a, b, bits: z3.If(condition, term(a, bits), term(b, bits))
        if isinstance(yes, list):
            return [a if same(a, b) else (choose(join([a]), join([b]), 8), 0) for a, b in zip(yes, no)]
        bits = int(kind[1:])
        # The smaller one of a sum and its largest value is the sum.
        different = term(yes, bits) != term(no, bits)
        if self.excluded(z3.And(z3.Not(condition), different)):
            return yes
        if self.excluded(z3.And(condition, different)):
            return no
        return choose(yes, no, bits)

    def join_ways(self, condition, ways, item):
        """What an if leaves in variables, and its own value if it has one"""
        before, results = self.local, []
        for way in (ways[0], ways[1] if len(ways) > 1 else ['else']):
            self.local = dict(before)
            results.append((self.block(way[1:], None), self.local))
        (yes, then), (no, otherwise) = results
        self.local = {name: x if x is otherwise[name] else self.selected(x, otherwise[name], condition, self.kinds[name]) for name, x in then.items()}
        self.ways.update((id(item), choice) for choice in (True, False))
        has_value = any(x[0] == 'result' for x in item if isinstance(x, list))
        return self.selected(yes, no, condition, self.kind_of(item)) if has_value else None

    # Numbers and vectors

    def compute(self, name, rest):
        shape, operation = name.split('.')
        self.used.add(name)
        plain = [x for x in rest if isinstance(x, str)]
        bits = int(re.match(r'[ivf](\d+)', plain[0] if name == 'v128.const' else shape)[1])
        if name == 'f32.const':
            return float_number(plain[0])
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
            return self.simd(bits, operation, values, lane, shape)
        if shape == 'f32':
            return calculate(operation, *values, vector=False)
        if operation.startswith('trunc_sat_f32'):
            return truncated(values[0], operation[-1] == 's')
        if operation == 'reinterpret_f32':
            return values[0]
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

    def simd(self, bits, name, values, lane, shape):
        a, size, half, signed = values[0], bits // 8, bits // 2, name[-1] == 's'
        if shape == 'f32x4' and not name.startswith(('splat', 'extract', 'replace')):
            return [part for lane in zip(*(lanes(value, 32) for value in values)) for part in split(calculate(name, *lane, vector=True), 4)]
        if name.startswith('trunc_sat_f32'):
            return [part for value in lanes(a, 32) for part in split(truncated(value, signed), 4)]
        if name == 'relaxed_trunc_f32x4_s':
            return [part for value in lanes(a, 32) for part in split(relaxed_truncated(value), 4)]
        if name == 'shuffle':
            return [(values[0] + values[1])[i] for i in lane]
        if name == 'swizzle':
            return [(a[i] if i < 16 else 0) if isinstance(i, int) else (self.chosen(a, join([i])), 0) for i in values[1]]
        if name == 'relaxed_swizzle':
            return [(a[i] if i < 16 else 0 if i > 127 else (free(8), 0)) if isinstance(i, int) else (self.relaxed_byte(a, join([i])), 0) for i in values[1]]
        if name in RELAXED:
            return each(RELAXED[name], bits, *values)
        if name == 'splat':
            return split(a, size) * (16 // size)
        if name == 'all_true':
            return applied(lambda *x: flag(z3.And(*(value != 0 for value in x)), 32), bits, *lanes(a, bits))
        if name == 'bitmask':
            half = 1 << bits - 1
            highest = [z3.BitVecVal(0, 1) if most(x) < half else z3.BitVecVal(1, 1) if always_set(x) & half else z3.Extract(bits - 1, bits - 1, x)
                       for x in (term(x, bits) for x in reversed(lanes(a, bits)))]
            found = z3.Concat(*highest)
            return z3.simplify(found).as_long() if all(map(z3.is_bv_value, highest)) else z3.ZeroExt(32 - len(highest), found)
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

    @staticmethod
    def chosen(parts, index):
        """One of 16 bytes, or zero if the index is larger"""
        value = z3.BitVecVal(0, 8)
        for i, part in enumerate(parts):
            if i & ~settable(index) == 0:
                value = z3.If(index == i, term(join([part]), 8), value)
        return value

    def relaxed_byte(self, parts, index):
        """The same, but numbers from 16 to 127 can give zero or another byte"""
        if not settable(index) & 0x70:
            return self.chosen(parts, index)
        return where(z3.Or(z3.ULT(index, 16), index < 0), self.chosen(parts, index))

    def shifted(self, name, parts, count):
        """One lane. If it has several terms, or one that remains as a whole, a
        shift by whole bytes moves them."""
        kept = parts[:len(parts) - count // 8] if name == 'shl' else parts[count // 8:]
        if count % 8 == 0 and (isinstance(parts[0], int) or run_of(parts) < len(parts) or
                               z3.is_bv(whole := join(kept)) and whole.decl().kind() != z3.Z3_OP_EXTRACT):
            if name == 'shr_s':
                return split(applied(lambda x: extended(x, 8 * len(parts), True), 8 * len(kept), join(kept)), len(parts)) \
                    if count else parts
            return [0] * (count // 8) + kept if name == 'shl' else kept + [0] * (count // 8)
        return split(applied(lambda x: SHIFT[name](x, z3.BitVecVal(count, x.size())), 8 * len(parts), join(parts)), len(parts))

    def bitwise(self, name, values):
        """Byte by byte. Those that are kept or cleared stay what they are."""
        result = []
        while len(result) < len(values[0]):
            rest = [value[len(result):] for value in values]
            if name in ('and', 'or', 'xor') and condition_of(rest[1][0]) is None and (isinstance(rest[0][0], int) or condition_of(rest[0][0]) is not None):
                rest.reverse()
            parts = [value[0] for value in rest]
            choice = parts[-1]
            if name == 'and' and 0 in parts or name == 'andnot' and choice == 255:
                result.append(0)
            elif name == 'or' and 255 in parts:
                result.append(255)
            elif name == 'and' and 255 in parts:
                result.append(parts[parts[0] == 255])
            elif name in ('or', 'xor') and 0 in parts:
                result.append(parts[parts[0] == 0])
            elif name == 'bitselect' and (choice in (0, 255) or same(parts[0], parts[1])):
                result.append(parts[choice == 0])
            elif name in ('bitselect', 'and', 'andnot') and condition_of(choice) is not None:
                yes, no = (term(join([part]), 8) for part in {'and': (parts[0], 0), 'andnot': (0, parts[0])}.get(name, parts[:2]))
                result.append((z3.If(condition_of(choice), yes, no), 0))
            else:
                count = common_run(rest)
                result += split(applied(BITWISE[name], 8 * count, *(join(value[:count]) for value in rest)), count)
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
