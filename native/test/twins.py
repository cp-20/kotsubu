"""Prove that the assembly of the package does the same as the C code which the
tests with sanitizers and the proofs about memory have instead. This is also for
the few other places where they see something else than the package has.

    twins.py DIRECTORY

The directory has each subject of twins.c twice as text, from wasm-dis: NAME with
the assembly, and NAME_C with the C code. symbolic.py executes both. For all
inputs, z3 has to prove that the assembly

- returns the same, and writes the same numbers to the same addresses,
- reads what the C code reads, and nothing else. It may also read a static
  variable if it can't miss it.

Tables, the data of a file, and lists have addresses that depend on the data. So
these addresses are terms. What is there can be anything: a load gets new
variables, and another one gets the same if it certainly has the same address,
and if the same has been written before. What an address is that is a number
here, for example of a static variable, no other one leads to.

For each way through both, there are numbers for a run in a real engine. They go
to runs.json, for replay.mjs.
"""
import collections
import glob
import itertools
import json
import os
import random
import re
import sys
import z3
import prove
from prove import LIMIT, Recorder, Refused, by_name, check_doubt, named, normal, numbers, proven, unseen, variables_of
from symbolic import Module, constant, join, run, split, term

IN, OUT = 0x100000, 0x130000
# Everything that exists twice, or that is in assembly: the macro, or the function
# around it. Each one is part of a function in twins.c.
VERSIONS = {
    'zlib-reader.c': {'COPY_ENTRIES', 'START', 'FILL', 'LOOK_AT_TOKEN', 'PUT_TOKEN'},
    'vp8l-symbols.c': {'start_of', 'value_for'},
    'jpeg-lanes.h': {'lane_word', 'lanes_rounds'},
    'jpeg-coefficients.h': {'FEW_DROP', 'FEW_LOOK', 'FEW_FIRST', 'FEW_NEXT'},
    # The first one has no instruction in it. The others stop tests at operands that nobody may use.
    'simd.h': {'IN_ORDER', 'FINE_FACTOR', 'FINE_MASK', 'FINE_PLACES'},
}
# Functions with ways that nothing goes here, because they are the same C code
PARTLY = {'read_tokens': 'what happens with rare tokens'}
PAIRS, FAULTS = [], []
NEAR = 64  # bytes. Loads with this distance can have bytes in common.
FIRST = 1024  # No object has a lower address, see --global-base of the linker.


def summands(x):
    return [y for child in x.children() for y in summands(child)] if z3.is_app_of(x, z3.Z3_OP_BADD) else [x]


class Place:
    """Bytes in memory at an address that is a term, by their distance from it.
    time: how often something was written before"""

    def __init__(self, address, time, bytes=()):
        self.address, self.time, self.bytes, self.seen = address, time, dict(bytes), set()


class Twin(Recorder):
    """A run of one version. That of the assembly starts with what `plain`, a run
    of the C code, has found."""

    def __init__(self, module, decisions=(), plain=None):
        super().__init__(module, decisions)
        self.plain, self.places, self.stores, self.numbers, self.examples = plain, [], [], {}, {}
        self.known, self.checked = [], 0  # Conditions for the inputs
        # What the C code loads from these static variables is certainly inside
        # of them: that's what the proofs about memory have to show.
        self.inside = set()
        # What is certain about the numbers in static variables
        self.contents = {}
        # What the assembly loads from these static variables, if the C code
        # calculates it instead: functions of the distance from their start
        self.tables = {}
        # Inputs that are pointers. The code writes only with these,
        self.pointers = set()
        # or with these, which are the numbers of places behind other pointers,
        self.numbers_of_places = set()
        # and reads something with these that can overlap.
        self.streams = set()
        # Inputs that point to other memory than static variables, too
        self.elsewhere = set()
        # Whether what it writes with one of them can't overlap with what it
        # writes with others, or with what it reads. Otherwise, both versions
        # have to do everything in the same order.
        self.apart = False
        if plain:
            self.places = [Place(place.address, place.time, place.bytes) for place in plain.places]
            self.known = [*plain.known, *plain.path]

    def premises(self):
        return z3.And(*self.known, *self.path)

    def surely(self, a, b):
        """Whether two terms are equal for all inputs that lead here"""
        return proven((self.premises(), a, b, []), PROVEN)

    def holds(self, condition):
        """Go only where some input leads."""
        if not isinstance(condition, int):
            for value in (True, False):
                if self.surely(condition != 0, z3.BoolVal(value)):
                    return value
        return super().holds(condition)

    # ---- Addresses ----

    def example(self, address):
        """The address for some inputs that lead here"""
        if self.checked != len(self.known) + len(self.path):
            self.checked = len(self.known) + len(self.path)
            premises = self.premises()
            if not z3.is_true(z3.simplify(z3.substitute(premises, *self.values(premises)))):
                self.numbers.update((x.decl().name(), value) for x, value in some_values(premises))
                self.examples = {}
        if address.get_id() not in self.examples:
            self.examples[address.get_id()] = address, numbers([address], self.values(address))[0]
        return self.examples[address.get_id()][1]

    def values(self, *terms):
        for name, x in variables_of(*terms).items():
            self.numbers.setdefault(name, z3.BitVecVal(random.getrandbits(x.size()), x.size()))
        return [(x, self.numbers[name]) for name, x in variables_of(*terms).items()]

    def find(self, address):
        """The place with this address, and how far it is behind it"""
        here, time = self.example(address), 0 if self.apart else len(self.stores)
        for place in self.places:
            distance = (here - self.example(place.address) + NEAR) % (1 << 32) - NEAR
            if place.time == time and distance < NEAR and self.surely(address, place.address + distance):
                return place, distance
        self.places.append(Place(address, time))
        return self.places[-1], 0

    def static(self, address):
        """The name of a static variable if a part of the sum is an address in
        it, and how far this is from its start"""
        if variables_of(address).keys() & (self.pointers | self.streams | self.elsewhere):
            return None, 0
        # The simple form isn't always a sum: 32 + (x & 15) becomes joined bits.
        parts = [x.as_long() for x in (*z3.simplify(address).children(), *summands(address)) if z3.is_bv_value(x)]
        return next(((name, x - place.start) for name, place in self.module.variables.items() for x in parts if x in place), (None, 0))

    # ---- What the code does ----

    def place(self, address, offset):
        # This sum has more than 32 bits. No object is so low that a smaller
        # offset could lead to one from the other end.
        if not isinstance(address, int) and offset >= FIRST and \
                not self.surely(z3.ULE(address, z3.BitVecVal((1 << 32) - 1 - offset, 32)), z3.BoolVal(True)):
            raise Refused('an address can be too large')
        return address + offset

    def fetch(self, address, count):
        if isinstance(address, int):
            return super().fetch(address, count)
        name, distance = self.static(address)
        if not self.plain and name in self.inside and not distance:
            place = self.module.variables[name]
            self.known.append(z3.ULE(address - place.start, z3.BitVecVal(len(place) - count, 32)))
        place, start = self.find(address)
        if self.plain and name in self.tables and not place.bytes:
            index = z3.simplify(address - self.module.variables[name].start)
            place.bytes.update(enumerate(self.tables[name](index, count)))
        missing = [i for i in range(start, start + count) if i not in place.bytes]
        if missing and self.plain and not self.misses_nothing(address, count, name):
            raise Refused('the assembly reads something else than the C code')
        while missing:
            size = next((i for i, k in enumerate(missing) if k != missing[0] + i), len(missing))
            value = self.unknown(f'{"more" if self.plain else "load"}{sum(len(place.bytes) for place in self.places)}', 8 * size)
            place.bytes.update((missing[i], (value, i)) for i in range(size))
            if name in self.contents and size == count:
                self.known.append(self.contents[name](value))
            missing = missing[size:]
        place.seen.update(range(start, start + count))
        return [place.bytes[i] for i in range(start, start + count)]

    def misses_nothing(self, address, count, name):
        """Whether all of this is in a static variable, whatever the inputs are"""
        place = self.module.variables.get(name, range(0))
        return len(place) >= count and proven((z3.BoolVal(True), z3.ULE(address - place.start, z3.BitVecVal(len(place) - count, 32)),
                                               z3.BoolVal(True), []), PROVEN)

    def put(self, address, parts):
        if isinstance(address, int):
            return super().put(address, parts)
        names = [name for name in variables_of(normal(address)) if name in self.pointers | self.numbers_of_places]
        if len(names) != 1:
            raise Refused('it writes to something unknown')
        self.stores.append((names[0], address, parts))


PROVEN = set()  # goals


def some_values(*rules):
    """Values of variables for which all rules are true"""
    # The solver likes zeros. These are the differences to random numbers.
    noise = {x: random.getrandbits(x.size()) for x in variables_of(*rules).values()}
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', LIMIT)
    solver.add(z3.substitute(z3.And(*rules), *((x, x ^ value) for x, value in noise.items())))
    if solver.check() != z3.sat:
        raise Refused('z3 finds no numbers for a run of it')
    return [(x, z3.simplify(solver.model().eval(x, model_completion=True) ^ value)) for x, value in noise.items()]


def results(machine):
    """What a run leaves behind: eight bytes for each place that has a number as
    its address, and what it writes with each pointer, or with all of them"""
    places = sorted({i & ~7 for i in machine.written.difference(machine.module.stack)})
    found = {i: machine.read(i, 1, 64)[0] for i in places}
    stores = collections.defaultdict(list)
    for name, address, parts in machine.stores:
        stores[name if machine.apart else None].append((name, address, term(join(parts), 8 * len(parts))))
    return found, stores


def compare(plain, assembly):
    """The statements that prove that two runs do the same"""
    module = assembly.module
    if plain.returned is not None:
        yield term(assembly.returned, 32), term(plain.returned, 32)
    (places, stores), (other_places, other_stores) = results(plain), results(assembly)
    own = [place for name, place in module.variables.items() if name not in plain.module.variables]
    strange = (plain.written ^ assembly.written).difference(module.stack, *own)
    if strange:
        raise Refused(f'only one version writes to {named(module, strange)}')
    for i, value in places.items():
        yield other_places[i], value
    if [*map(len, stores.values())] != [len(other_stores[name]) for name in stores] or stores.keys() != other_stores.keys():
        raise Refused('the assembly writes more or less often than the C code')
    for key, pairs in stores.items():
        for (_, address, value), (_, other_address, other_value) in zip(pairs, other_stores[key]):
            if value.size() != other_value.size():
                raise Refused('the assembly writes more or less at once than the C code')
            yield other_address, address
            yield other_value, value
    # What they read. A static variable is always there.
    strange = (plain.wanted ^ assembly.wanted).difference(module.stack, *module.variables.values())
    if strange:
        raise Refused(f'only one version reads {named(module, strange)}')
    for place, other in zip(plain.places, assembly.places):
        if place.seen - other.seen:
            raise Refused('the C code reads something else than the assembly')


def rehearsal(plain, assembly):
    """Values for all variables of two runs, so that all of them have their own
    place in memory. What overlaps has the same bytes there."""
    module, rules, others = assembly.module, [assembly.premises()], collections.defaultdict(list)
    cells = itertools.count(0x104000 + random.randrange(16), NEAR)
    rules += [z3.BitVec(name, 32) == 0x110100 + 0x4000 * i for i, name in enumerate(sorted(assembly.pointers | assembly.streams))]
    rules += [z3.BitVec(name, 32) == 0x10 + 0x80 * i for i, name in enumerate(sorted(assembly.numbers_of_places))]
    for place in assembly.places:
        start, size = place.address + min(place.bytes), len(place.bytes)
        name, _ = assembly.static(place.address)
        if assembly.streams & variables_of(place.address).keys():
            for other in others['streams']:
                rules += [z3.Implies(place.address + i == other.address + k, term(join([x]), 8) == term(join([y]), 8))
                          for i, x in place.bytes.items() for k, y in other.bytes.items()]
            others['streams'].append(place)
        elif name:
            variable = module.variables[name]
            rules.append(z3.ULE(start - variable.start, z3.BitVecVal(len(variable) - size, 32)))
            rules += [z3.Or(z3.ULE(start + size, x), z3.ULE(x + n, start)) for x, n in others[name]]
            others[name].append((start, size))
        else:
            rules.append(start == next(cells))
    return some_values(*rules)


def recorded(machine, subject, values):
    """A run with these numbers for replay.mjs"""
    name, arguments, _ = machine.start
    module, terms = machine.module, []

    def later(x):
        """Where the value of a number or term will be"""
        terms.append(term(x, 32))
        return len(terms) - 1

    byte = lambda part: later(z3.ZeroExt(24, term(join([part]), 8)))
    addresses = (machine.given | machine.wanted).difference(module.constants, module.stack)
    before = [(later(i), byte(machine.at_first(i))) for i in addresses]
    before += [(later(place.address + i), byte(part)) for place in machine.places for i, part in place.bytes.items()]
    after = [(later(i), byte(machine.memory[i])) for i in machine.written.difference(module.stack)]
    after += [(later(address + i), byte(part)) for _, address, parts in machine.stores for i, part in enumerate(parts)]
    arguments, returned = [*map(later, arguments)], None if machine.returned is None else later(machine.returned)
    known = {x.decl().name() for x, _ in values}
    # What has no rules can be anything, but the same for both versions.
    others = [(x, random.Random(name).getrandbits(x.size())) for name, x in variables_of(*terms).items() if name not in known]
    found = numbers(terms, [*values, *((x, z3.BitVecVal(value, x.size())) for x, value in others)])
    pairs = lambda places: [(found[i], found[k]) for i, k in places]
    return {'subject': subject, 'name': name, 'arguments': [found[i] for i in arguments], 'stack': [module.stack.start, module.stack.stop],
            'before': pairs(before), 'after': pairs(after), 'returned': None if returned is None else found[returned]}


def prove_pair(subject, name, prepare, case):
    """Returns how many statements there are, what both versions have done, and
    their runs."""
    modules = [prove.MODULES[subject + version] for version in ('_C', '')]
    # The assembly can have some of its own. They move those of the compiler's
    # library, which nothing in here uses.
    moved = {name: place for name, place in modules[0].variables.items() if modules[1].variables.get(name) != place and not name.startswith('__')}
    if moved:
        raise Refused(f'the static variables of the C code are somewhere else in the assembly: {moved}')
    count, machines, runs = 0, [], []
    for plain in run(modules[0], name, lambda m: prepare(m, *case), Twin):
        machines.append((subject + '_C', plain))
        ways = 0
        for assembly in run(modules[1], name, lambda m: prepare(m, *case), lambda *start: Twin(*start, plain)):
            machines.append((subject, assembly))
            ways += 1
            statements = [(assembly.premises(), *pair, []) for pair in compare(plain, assembly)]
            for statement in statements:
                if not proven(statement, PROVEN):
                    raise Refused(f'the assembly has another result: {statement[1]} instead of {statement[2]}'[:300])
            count += len(statements)
            # A result that is wrong for a single input has to be refused.
            assembly.example(z3.BitVecVal(0, 32))
            assembly.rehearsals = [(by_name(assembly.values(assembly.premises(), *(x for pair in statements for x in pair[1:3]))), None, None)]
            check_doubt(random.choice(statements), assembly)
            values = rehearsal(plain, assembly)
            runs += [recorded(plain, subject + '_C', values), recorded(assembly, subject, values)]
        if not ways:
            raise Refused('nothing was compared')
    return count, machines, runs


def pair(subject, *cases):
    """prepare(machine, *case) puts the inputs of a function into memory, tells
    what is known about them, and returns the arguments."""
    def add(prepare):
        PAIRS.extend((subject, prepare.__name__, prepare, case) for case in cases or [()])
        return prepare
    return add


def pointer(machine, name):
    machine.pointers.add(name)
    return machine.unknown(name, 32)


def start_of(machine, name):
    return machine.module.variables[name].start


# ---- Wrong assembly ----

READS, WRITES, RESULT = 'the assembly reads something else', 'the assembly writes more or less', 'the assembly has another result'


def mistake(m, fault):
    m.write(IN, [m.unknown('x', 64)], 64)
    return IN, pointer(m, 'out'), m.unknown('table', 32), fault


for fault, reason in enumerate((None, READS, READS, WRITES, WRITES, WRITES, RESULT, RESULT, 'only one version writes', RESULT, RESULT)):
    FAULTS.append((reason, 'MISTAKES', 'mistake', mistake, (fault,)))


# ---- zlib-reader.c ----

TABLES = ('tokens', 64, 11), ('distance_table', 32, 8), ('size_table', 32, 7)


@pair('IN_ZLIB', *((table, bits) for table, (_, _, most) in enumerate(TABLES) for bits in range(most)))
def twice(m, table, bits):
    """The entries of a table a second time, behind the first ones"""
    name, size, _ = TABLES[table]
    m.write(start_of(m, name), [m.unknown(f'entry{i}', size) for i in range(1 << bits)], size)
    return table, bits


@pair('IN_ZLIB', (0,), (1,))
def token_step(m, more):
    m.write(IN, [m.unknown('bits', 64), m.unknown('have', 64)], 64)
    m.write(IN + 24, [m.unknown('in', 32), pointer(m, 'out')], 32)
    return IN, more


@pair('IN_ZLIB')
def token_loop(m):
    """One round of read_tokens(), which has four tokens. The usual ones have a
    length. Others leave the round for C code."""
    m.contents = {'tokens': lambda x: z3.And(x & 1 << 6 == 0, x >> 8 & 31 != 0)}
    m.streams = {'in'}
    out, used = pointer(m, 'out'), m.unknown('used', 3)
    # There is memory behind it.
    m.known.append(z3.ULE(out, z3.BitVecVal((1 << 32) - 4 * 32, 32)))
    # The input is an object in memory, and the limit is a place in it.
    start, limit = m.unknown('in', 32), m.unknown('limit', 32)
    m.known += [z3.UGE(start, FIRST), z3.ULE(start, z3.BitVecVal((1 << 32) - (1 << 28) - 64, 32)), z3.ULE(limit, 1 << 28)]
    m.write(IN + 24, [start, out, z3.ZeroExt(29, used)], 32)
    return IN, limit


# ---- jpeg-lanes.h ----

@pair('IN_LANES')
def word(m):
    m.inside = {'lane_bytes'}
    return m.unknown('place', 32), OUT


@pair('IN_LANES', *((round, wide) for wide in (0, 1) for round in (47, 46)))
def turn(m, round, wide):
    """One round or two. All others are repetitions: the round in front of a
    round leaves its table in a variable.

    The order of what different lanes do is not the same in both versions. That
    makes no difference, because each lane writes to its own place, which
    nothing in here reads: a turn starts only if there is room for all that it
    can find in front of the list of the next lane, see lane_room. Only idle
    lanes share a place, see lane_rests(). They all write the same there."""
    m.write(start_of(m, 'lane_x'), [m.unknown(f'x{i}', 64) for i in range(4)], 64)
    m.numbers_of_places = {f'to{i}' for i in range(4)}
    m.write(start_of(m, 'lane_to'), [m.unknown(f'to{i}', 32) for i in range(4)], 32)
    # The memory of all lanes
    m.streams = {'lists', 'slots'}
    for name in m.streams:
        m.write(start_of(m, 'lane_' + name), [m.unknown(name, 32)], 32)
    steps = m.unknown('steps', 32)
    m.write(start_of(m, 'lane_steps'), [steps], 32)
    m.elsewhere = {'steps'}
    m.inside = {'lane_bytes'}
    # They have only the bits of ROOM, PLAIN and LEFT_MASK, see lanes_ready().
    m.contents = {'lane_masks': lambda x: x & ~(127 << 32 | 1 << 15 | 127) == 0}

    def addresses(index, count):
        """What lanes_ready() puts into lane_tables: steps_of() for the kind and
        for 1, which the C code calls itself. check_sources() looks at that."""
        if count != 8 or not m.surely(index & 7, z3.BitVecVal(0, 32)):
            raise Refused('it reads parts of an address')
        byte = lambda address: z3.ZeroExt(24, term(join(m.fetch(address, 1)), 8))
        number, kind = z3.LShR(index, 3) & 63, z3.LShR(index, 9) & 3
        part = byte(start_of(m, 'lane_part') + number)
        [tables] = m.read(start_of(m, 'part_tables'), 1, 32)
        first = (byte(start_of(m, 'lanes') + tables + (part & 15)) & 1) * 4
        table = lambda kind: steps + ((first + kind) << 12 + wide) * 8
        return split(z3.Concat(table(1), table(kind)), 8)

    m.tables = {'lane_tables': addresses}
    m.apart = True
    return round, wide


# ---- jpeg-coefficients.h ----

@pair('IN_COEFFICIENTS')
def few_drop(m):
    m.write(IN, [m.unknown('word', 64), m.unknown('drop', 64)], 64)
    return IN,


@pair('IN_COEFFICIENTS', (0,), (1,))
def few_look(m, first):
    m.write(IN, [m.unknown('word', 64), m.unknown('sum', 64)], 64)
    return IN, m.unknown('table', 32), first


# ---- vp8l-symbols.c ----

@pair('IN_SYMBOLS')
def second_entry(m):
    return m.unknown('tables', 32), m.unknown('place', 32), m.unknown('entries', 32)


@pair('IN_SYMBOLS')
def pixel_start(m):
    """The pixels are a block of malloc(), so they start at a multiple of 4."""
    return m.unknown('p', 32), z3.Concat(m.unknown('pixels', 30), z3.BitVecVal(0, 2))


# ---- Everything ----

def versions(text):
    """The names of the macros and functions that exist twice in a source, or
    that have assembly"""
    lines, found = text.split('\n'), set()

    def around(i):
        while i and lines[i - 1].endswith('\\'):
            i -= 1
        while i and not re.match(r'#define \w|(?!PROMISE\b)\w+\(', lines[i]):
            i -= 1
        return re.match(r'(?:#define )?(\w+)', lines[i])[1]

    for i, line in enumerate(lines):
        if '__asm' in line or re.search(r'\basm\b *(volatile)?\b *\(', line):
            found.add(around(i))
        elif re.match(r'# *(el)?if.*(__has_feature|__SANITIZE_)', line):
            # The names in front of #else, and those behind it
            names, depth, end = [set()], 1, i + 1
            while depth:
                if depth == 1 and re.match(r'# *el', lines[end]):
                    names.append(set())
                elif name := re.match(r'#define (\w+)|(?!PROMISE\b)(\w+)\(', lines[end]):
                    names[-1].add(name[1] or name[2])
                depth += bool(re.match(r'# *if', lines[end])) - bool(re.match(r'# *endif', lines[end]))
                end += 1
            found |= len(names) > 1 and set.intersection(*names) or {around(i)}
    return found


def check_sources():
    """All places with two versions have to be in VERSIONS. twins.c repeats a
    macro. And turn() relies on what is in the tables of the lanes."""
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
    text = lambda name: open(os.path.join(root, name)).read()
    [macro] = re.findall(r'^#define DROP.*$', text('test/twins.c'), re.M)
    if macro not in text('zlib-reader.c').split('\n'):
        sys.exit('zlib-reader.c has another DROP than twins.c')
    for line in ('return lane_steps + ENTRIES(((lanes.tables[part & 15] & 1) * 4 + kind) * TABLE);',
                 'lane_tables[kind * 64 + n] = (LaneTables) { (uint32_t) (uintptr_t) steps_of(part, kind), (uint32_t) (uintptr_t) steps_of(part, 1) };',
                 'const int part = lane_part[n] = n % lanes.parts;'):
        if line not in text('jpeg-lanes.h'):
            sys.exit(f'jpeg-lanes.h has to have this for turn(): {line}')
    files = [os.path.relpath(path, root) for path in glob.glob(f'{root}/**/*.[ch]', recursive=True)]
    found = {file: names for file in files if not file.startswith(('test/', 'proofs/', 'build/')) if (names := versions(text(file)))}
    if found != VERSIONS:
        sys.exit(f'The sources have other places with two versions than twins.py knows: {found}')


def check(subject, name, prepare, case):
    random.seed(f'{subject} {name} {case}')
    try:
        return prove_pair(subject, name, prepare, case)
    except (Refused, ValueError) as reason:
        return str(reason), [], []


def main():
    check_sources()
    [directory] = sys.argv[1:]
    if directory == '--sources':
        return
    for subject in ('MISTAKES', 'IN_ZLIB', 'IN_LANES', 'IN_COEFFICIENTS', 'IN_SYMBOLS'):
        for version in ('', '_C'):
            with open(f'{directory}/{subject}{version}.wat', encoding='latin-1') as text, open(f'{directory}/{subject}{version}.map') as map:
                prove.MODULES[subject + version] = Module(text.read(), map.read())
    for reason, *job in FAULTS:
        answer, _, _ = check(*job)
        if isinstance(answer, int) != (reason is None) or reason and reason not in answer:
            sys.exit(f'{job[3]} should give "{reason or "no mistake"}", but the answer was {answer}')
    print(f'{len(FAULTS) - 1} mistakes in assembly are noticed.')
    ways, all_runs, failed, same = set(), [], False, collections.Counter()
    for job in PAIRS:
        answer, machines, runs = check(*job)
        all_runs += runs
        if isinstance(answer, int):
            same[job[1]] += answer
        else:
            print(f'{job[1]}{job[3]}: {answer}', flush=True)
            failed = True
        for subject, machine in machines:
            places = prove.branches(prove.MODULES[subject])
            ways |= {(subject, *places[item][:2], way) for item, way in machine.ways if item in places}
    for name, count in same.items():
        print(f'{name}: {count} results are the same')
    for function, way in unseen(ways):
        if function not in PARTLY:
            print(f'{function}: nothing goes where this is {way}'[:300])
            failed = True
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(all_runs, file)
    sys.exit(failed)


if __name__ == '__main__':
    main()
