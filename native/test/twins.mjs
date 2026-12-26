// Prove that the assembly of the package does the same as the C code which the tests with sanitizers and the proofs about
// memory have instead. This is also for the few other places where they see something else than the package has.
//
//     twins.mjs DIRECTORY
//     twins.mjs --sources    only look for places with two versions that nobody compares
//
// The directory has each subject of twins.c twice as text, from wasm-dis: NAME with the assembly, and NAME_C with the C
// code. symbolic.mjs executes both. For all inputs, z3 has to prove that the assembly
//
// - returns the same, and writes the same numbers to the same addresses,
// - reads what the C code reads, and nothing else. It may also read a static variable or a table if it can't miss it.
//
// Tables, the data of a file, and lists have addresses that depend on the data. So these addresses are terms. What is there
// can be anything: a load gets new variables, and another one gets the same if it certainly has the same address, and if the
// same has been written before. What an address is that is a number here, for example of a static variable, no other one
// leads to.
//
// For each way through both, there are numbers for a run in a real engine. They go to runs.json, for replay.mjs.
import { globSync, readFileSync, writeFileSync } from "node:fs";
import { join as path } from "node:path";
import { answers } from "./pool.mjs";
import { LIMIT, Recorder, Refused, checkDoubt, moduleOf, named, normal, numbers, proven, unseen, useDirectory, variablesOf, waysOf } from "./prove.mjs";
import * as random from "./random.mjs";
import { Range, Stuck, isKnown, join, run, split, term } from "./symbolic.mjs";
import { And, BitVec, BitVecVal, BoolVal, Concat, Extract, Implies, LShR, Op, Or, Solver, UGE, ULE, ULT, ZeroExt, forget, isTrue, simplify, substitute } from "./z3.mjs";

const IN = 0x100000, OUT = 0x130000;
// Everything that exists twice, or that is in assembly: the macro, or the function around it. Each one is part of a function
// in twins.c.
const VERSIONS = {
    "jpeg-coefficients.h": ["FEW_DROP", "FEW_FIRST", "FEW_LOOK", "FEW_NEXT"],
    "jpeg-lanes.h": ["BEGINS", "lane_word", "narrow_rounds", "wide_rounds"],
    // The first one has no instruction in it. The others stop tests at operands that nobody may use.
    "simd.h": ["FINE_FACTOR", "FINE_MASK", "FINE_PLACES", "IN_ORDER"],
    // This only stops tests, if something happens that never should.
    "strips.c": ["NEVER_IF"],
    "vp8l-symbols.c": ["start_of", "value_for"],
    "zlib-reader.c": ["COPY_ENTRIES", "FILL", "LOOK_AT_TOKEN", "PUT_TOKEN", "START", "TWO_TOKENS"],
};
// Functions with ways that nothing goes here, and how many there are at most
const PARTLY = {
    turn: 1, // listed() asks whether there are sums, and if there are none, place_of() asks once more.
    // Behind a copy, the loop asks whether read_rare() gave no bytes. The length of a match is at least 3.
    read_tokens: 1,
    read_first_tokens: 1,
};
// Functions whose C code has more ways: it is compiled without optimization. So it asks for the values of constants, and has
// traps for numbers that no table contains.
const MORE_IN_C = ["read_tokens", "read_first_tokens"];
const PAIRS = [], FAULTS = [];
const NEAR = 64; // bytes. Loads with this distance can have bytes in common.
const FIRST = 1024; // No object has a lower address, see --global-base of the linker.
const ALL = 2 ** 32;

const many = (count, f) => Array.from({ length: count }, (_, i) => f(i));
const summands = x => x.kind === Op.BADD ? x.parts.flatMap(summands) : [x];
const namesIn = x => new Set([...variablesOf(x)].map(x => x.name));

function stop(reason) {
    console.error(reason);
    process.exit(1);
}

/** Bytes in memory at an address that is a term, by their distance from it. time: how often something was written before */
class Place {
    seen = new Set();

    /** loads: the new variables in these bytes, with the distance and the number of their bytes */
    constructor(address, time, bytes = [], loads = []) {
        this.address = address;
        this.time = time;
        this.bytes = new Map(bytes);
        this.loads = [...loads];
    }
}

const PROVEN = new Set(); // goals of this comparison

/** Whether a condition is true for all inputs with these premises */
const always = (premises, condition) => proven([premises, condition, BoolVal(true), []], PROVEN);

/** A run of one version. That of the assembly starts with what `plain`, a run of the C code, has found. */
class Twin extends Recorder {
    places = [];
    stores = [];
    numbers = new Map();
    examples = new Map();
    // Conditions for the inputs
    known = [];
    checked = 0;
    // What the C code loads from these static variables is certainly inside of them: that's what the proofs about memory have
    // to show.
    inside = new Set();
    // What is certain about the numbers in static variables, and about those behind pointers
    contents = {};
    // What the assembly loads from these static variables, if the C code calculates it instead: functions of the distance from
    // their start
    tables = {};
    // Names of inputs that are pointers. The code writes only with these,
    pointers = new Set();
    // or with these, which are the numbers of places behind other pointers,
    numbersOfPlaces = new Set();
    // and reads something with these that can overlap.
    streams = new Set();
    // Inputs that point to other memory than static variables, too. sizes: how much there is behind some of them. The assembly
    // may read more of this than the C code.
    elsewhere = new Set();
    sizes = {};
    // Which static variables nobody looks at behind the function, if it has returned this
    unused = () => [];
    // Whether what it writes with one of them can't overlap with what it writes with others, or with what it reads. Otherwise,
    // both versions have to do everything in the same order.
    apart = false;

    constructor(module, decisions, plain = null) {
        super(module, decisions);
        this.plain = plain;
        if (!plain) return;
        plain.joinStores();
        this.places = plain.places.map(place => new Place(place.address, place.time, place.bytes, place.loads));
        this.known = [...plain.known, ...plain.path];
    }

    premises() {
        return And(...this.known, ...this.path);
    }

    /** Whether two terms are equal for all inputs that lead here */
    surely(a, b) {
        return proven([this.premises(), a, b, []], PROVEN);
    }

    /** Go only where some input leads. */
    holds(condition) {
        if (!isKnown(condition)) for (const value of [true, false]) if (this.surely(condition.ne(0), BoolVal(value))) return value;
        return super.holds(condition);
    }

    // ---- Addresses ----

    /** The address for some inputs that lead here */
    example(address) {
        if (this.checked !== this.known.length + this.path.length) {
            this.checked = this.known.length + this.path.length;
            const premises = this.premises();
            if (!isTrue(simplify(substitute(premises, this.values(premises))))) {
                for (const [x, value] of someValues([premises])) this.numbers.set(x, value);
                this.examples.clear();
            }
        }
        if (!this.examples.has(address)) this.examples.set(address, Number(numbers([address], this.values(address))[0]));
        return this.examples.get(address);
    }

    values(...terms) {
        return [...variablesOf(...terms)].map(x => {
            if (!this.numbers.has(x)) this.numbers.set(x, BitVecVal(random.bits(x.size), x.size));
            return [x, this.numbers.get(x)];
        });
    }

    /** The place with this address, and how far it is behind it. Nothing that the code writes changes a constant. */
    find(address, isConstant) {
        const here = this.example(address), time = this.apart || isConstant ? 0 : this.stores.length;
        for (const place of this.places) {
            const distance = (here - this.example(place.address) + NEAR + ALL) % ALL - NEAR;
            if (place.time === time && distance < NEAR && this.surely(address, place.address.add(distance))) return [place, distance];
        }
        this.places.push(new Place(address, time));
        return [this.places.at(-1), 0];
    }

    /** The name of a static variable if a part of the sum is an address in it, and how far this is from its start */
    static(address) {
        if (!namesIn(address).isDisjointFrom(this.pointers.union(this.streams).union(this.elsewhere))) return [null, 0];
        // The simple form isn't always a sum: 32 + (x & 15) becomes joined bits.
        const parts = [...simplify(address).parts, ...summands(address)].filter(x => x.size && x.value !== null).map(x => Number(x.value));
        for (const [name, place] of this.module.variables) for (const x of parts) if (place.has(x)) return [name, x - place.start];
        return [null, 0];
    }

    // ---- What the code does ----

    place(address, offset) {
        if (isKnown(address)) return address + offset;
        // This sum has more than 32 bits. No object is so low that a smaller offset could lead to one from the other end.
        if (offset >= FIRST && !this.surely(ULE(address, ALL - 1 - offset), BoolVal(true))) throw new Refused("an address can be too large");
        return offset ? address.add(offset) : address;
    }

    fetch(address, count) {
        if (isKnown(address)) return super.fetch(address, count);
        const [name, distance] = this.static(address), pointer = [...namesIn(address).intersection(this.elsewhere)][0], variable = this.module.variables.get(name) ?? new Range(0, 0);
        const isConstant = name !== null && this.module.constants.has(variable.start);
        // Without a branch, an address can look as if it depends on the data where only one is left.
        if (isConstant && this.surely(address, BitVecVal(this.example(address), 32))) return super.fetch(this.example(address), count);
        if (!this.plain && this.inside.has(name) && !distance) this.known.push(ULE(address.sub(variable.start), variable.size - count));
        const [place, start] = this.find(address, isConstant);
        if (this.plain && this.tables[name] && !place.bytes.size) this.tables[name](simplify(address.sub(variable.start)), count).forEach((part, i) => place.bytes.set(i, part));
        let missing = many(count, i => start + i).filter(i => !place.bytes.has(i));
        // A static variable that has room for this, whatever the inputs are, can't be missed.
        const isInTable = () => this.sizes[pointer] && this.surely(ULE(address.sub(BitVec(pointer, 32)), this.sizes[pointer] - count), BoolVal(true));
        if (missing.length && this.plain && !isInTable() && !(variable.size >= count && always(BoolVal(true), ULE(address.sub(variable.start), variable.size - count)))) {
            throw new Refused("the assembly reads something else than the C code");
        }
        while (missing.length) {
            const end = missing.findIndex((k, i) => k !== missing[0] + i), size = end < 0 ? missing.length : end;
            const value = this.unknown(`${this.plain ? "more" : "load"}${this.places.reduce((sum, place) => sum + place.bytes.size, 0)}`, 8 * size);
            split(value, size).forEach((part, i) => place.bytes.set(missing[i], part));
            place.loads.push([value, missing[0], size]);
            const contents = this.contents[name ?? pointer];
            if (contents && size === count) this.known.push(contents(value, count));
            missing = missing.slice(size);
        }
        return many(count, i => {
            place.seen.add(start + i);
            return place.bytes.get(start + i);
        });
    }

    put(address, parts) {
        if (isKnown(address)) return super.put(address, parts);
        const names = [...namesIn(normal(address)).intersection(this.pointers.union(this.numbersOfPlaces))];
        if (names.length !== 1) throw new Refused("it writes to something unknown");
        this.addStore(names[0], address, parts);
    }

    addStore(name, address, parts) {
        // This can replace a part of what it has just written there, or all of it. Then both are one.
        const [last, before, old] = this.stores.at(-1) ?? [];
        if (name === last && old.length >= parts.length) {
            const distance = (this.example(address) - this.example(before) + ALL) % ALL;
            if (distance + parts.length <= old.length && this.surely(address, before.add(distance))) {
                this.stores[this.stores.length - 1] = [name, before, old.toSpliced(distance, parts.length, ...parts)];
                return;
            }
        }
        this.stores.push([name, address, parts]);
    }

    /** Join what could only be joined with everything that is known at the end. The times of loads count what is left. */
    joinStores() {
        const all = this.stores, times = [0];
        this.stores = [];
        for (const store of all) {
            this.addStore(...store);
            times.push(this.stores.length);
        }
        for (const place of this.places) place.time = times[place.time];
    }
}

/** Values of variables for which all rules are true */
function someValues(rules) {
    // The solver likes zeros. These are the differences to random numbers.
    const noise = [...variablesOf(...rules)].map(x => [x, random.bits(x.size)]);
    using solver = new Solver("QF_BV", LIMIT);
    solver.add(substitute(And(rules), noise.map(([x, value]) => [x, x.xor(value)])));
    if (solver.check() !== "sat") throw new Refused("z3 finds no numbers for a run of it");
    return noise.map(([x, value]) => [x, simplify(solver.value(x).xor(value))]);
}

/** What a run leaves behind: eight bytes for each place that has a number as its address, and what it writes with each
 * pointer, or with all of them */
function results(machine) {
    const places = [...new Set([...machine.written.difference(machine.module.stack)].map(i => i - i % 8))].sort((a, b) => a - b);
    const stores = new Map();
    machine.joinStores();
    for (const [name, address, parts] of machine.stores) {
        const key = machine.apart ? name : null;
        if (!stores.has(key)) stores.set(key, []);
        stores.get(key).push([address, term(join(parts), 8 * parts.length)]);
    }
    return { places: new Map(places.map(i => [i, machine.read(i, 1, 64)[0]])), stores };
}

/** The statements that prove that two runs do the same */
function* compare(plain, assembly) {
    const { module } = assembly;
    if (plain.returned !== null) yield [term(assembly.returned, 32), term(plain.returned, 32)];
    const first = results(plain), second = results(assembly);
    const outside = (set, places) => places.reduce((rest, place) => rest.difference(place), set.difference(module.stack));
    const own = [...module.variables].filter(([name]) => !plain.module.variables.has(name)).map(([, place]) => place);
    let strange = outside(plain.written.symmetricDifference(assembly.written), own);
    if (strange.size) throw new Refused(`only one version writes to ${named(module, strange)}`);
    const unused = plain.unused(plain.returned).map(name => plain.module.variables.get(name));
    for (const [i, value] of first.places) if (!unused.some(place => place.has(i))) yield [second.places.get(i), value];
    if (first.stores.size !== second.stores.size || [...first.stores].some(([key, stores]) => stores.length !== second.stores.get(key)?.length)) {
        throw new Refused("the assembly writes more or less often than the C code");
    }
    for (const [key, stores] of first.stores) {
        for (const [i, [address, value]] of stores.entries()) {
            const [otherAddress, otherValue] = second.stores.get(key)[i];
            if (value.size !== otherValue.size) throw new Refused("the assembly writes more or less at once than the C code");
            yield [otherAddress, address];
            yield [otherValue, value];
        }
    }
    // What they read. A static variable is always there.
    strange = outside(plain.wanted.symmetricDifference(assembly.wanted), [...module.variables.values()]);
    if (strange.size) throw new Refused(`only one version reads ${named(module, strange)}`);
    if (plain.places.some((place, i) => !place.seen.isSubsetOf(assembly.places[i].seen))) throw new Refused("the C code reads something else than the assembly");
}

const byteOf = part => term(join([part]), 8);

const isNear = (machine, place, names) => !namesIn(place.address).isDisjointFrom(names);

/** Values for all variables of two runs, so that all of them have their own place in memory. What overlaps has the same bytes
 * there. What the code reads with a pointer that it also writes with is near these places. */
function rehearsal(assembly) {
    const { module } = assembly, rules = [assembly.premises()], streams = [], used = new Map();
    let cell = 0x104000 + random.some(16);
    const start = (names, first, step) => [...names].sort().forEach((name, i) => rules.push(BitVec(name, 32).eq(first + step * i)));
    start(assembly.pointers.union(assembly.streams), 0x110100, 0x4000);
    start(assembly.numbersOfPlaces, 0x10, 0x80);
    for (const place of assembly.places) {
        const start = place.address.add(Math.min(...place.bytes.keys())), { size } = place.bytes, [name] = assembly.static(place.address);
        if (!namesIn(place.address).isDisjointFrom(assembly.streams)) {
            for (const other of streams) {
                for (const [i, x] of place.bytes) for (const [k, y] of other.bytes) rules.push(Implies(place.address.add(i).eq(other.address.add(k)), byteOf(x).eq(byteOf(y))));
            }
            streams.push(place);
        } else if (name) {
            const variable = module.variables.get(name), others = used.get(name) ?? [];
            rules.push(ULE(start.sub(variable.start), variable.size - size), ...others.map(([x, n]) => Or(ULE(start.add(size), x), ULE(x.add(n), start))));
            used.set(name, [...others, [start, size]]);
        } else if (!isNear(assembly, place, assembly.pointers)) {
            rules.push(start.eq(cell));
            cell += NEAR;
        }
    }
    const values = new Map(someValues(rules));
    if (!assembly.apart) followMemory(assembly, values);
    return values;
}

/** Changes the values that the code loads with its pointers to those which are there at that time. */
function followMemory(machine, values) {
    const memory = new Map(), byte = (value, i) => value >> BigInt(8 * i) & 255n;
    const valueOf = x => values.get(x) ?? BitVecVal(random.bitsFor(x.name, x.size), x.size);
    const now = terms => numbers(terms, [...variablesOf(...terms)].map(x => [x, valueOf(x)]));
    const load = place => {
        const start = Number(now([place.address])[0]);
        for (const [load, first, size] of place.loads) {
            const [variable] = variablesOf(load), [value] = now([variable]);
            const parts = many(size, i => {
                const at = start + first + i;
                if (!memory.has(at)) memory.set(at, byte(BigInt(value), i));
                return memory.get(at);
            });
            values.set(variable, BitVecVal(parts.reduceRight((sum, part) => sum << 8n | part, 0n), 8 * size));
        }
    };
    machine.places.filter(place => isNear(machine, place, machine.streams)).forEach(load);
    const near = machine.places.filter(place => isNear(machine, place, machine.pointers));
    for (const [time, store] of [...machine.stores, null].entries()) {
        near.filter(place => place.time === time).forEach(load);
        if (!store) break;
        const [, address, parts] = store, [start, value] = now([address, term(join(parts), 8 * parts.length)]);
        parts.forEach((_, i) => memory.set(Number(start) + i, byte(BigInt(value), i)));
    }
}

/** A run with these numbers for replay.mjs */
function recorded(machine, subject, values) {
    const { module } = machine, { name, arguments: given } = machine.start, terms = [];
    /** Where the value of a number or term will be */
    const later = x => terms.push(term(x, 32)) - 1;
    const pair = (address, part) => [later(address), later(ZeroExt(24, byteOf(part)))];
    const before = [...machine.given.union(machine.wanted).difference(module.constants).difference(module.stack)].map(i => pair(i, machine.atFirst(i)));
    // What the code itself has written before isn't there at first.
    const stores = machine.stores.map(([, address, parts]) => [later(address), parts.length]);
    const loaded = machine.places.flatMap(place => [...place.bytes].map(([i, part]) => [pair(place.address.add(i), part), place.time]));
    const after = [...machine.written.difference(module.stack)].map(i => pair(i, machine.memory.get(i)));
    for (const [, address, parts] of machine.stores) after.push(...parts.map((part, i) => pair(address.add(i), part)));
    const own = given.map(later), returned = machine.returned === null ? null : later(machine.returned);
    // What has no rules can be anything, but the same for both versions.
    const others = [...variablesOf(...terms)].filter(x => !values.has(x)).map(x => [x, BitVecVal(random.bitsFor(x.name, x.size), x.size)]);
    const found = numbers(terms, [...values, ...others]).map(Number), both = pairs => [...new Map(pairs.map(([i, k]) => [found[i], found[k]]))];
    const isWritten = ([[at], time]) => !machine.apart && stores.slice(0, time).some(([start, size]) => found[at] >= found[start] && found[at] < found[start] + size);
    before.push(...loaded.filter(byte => !isWritten(byte)).map(([pair]) => pair));
    return {
        subject, name, arguments: own.map(i => found[i]), stack: [module.stack.start, module.stack.end], before: both(before), after: both(after),
        returned: returned === null ? null : found[returned],
    };
}

/** Returns how many statements there are, what both versions have done, and their runs. */
function provePair({ subject, name, prepare, values }) {
    const modules = ["_C", ""].map(version => moduleOf(subject + version));
    // The assembly can have some of its own. They move those of the compiler's library, which nothing in here uses.
    const isMoved = ([name, place]) => !name.startsWith("__") && (modules[1].variables.get(name)?.start !== place.start || modules[1].variables.get(name).end !== place.end);
    const moved = [...modules[0].variables].filter(isMoved).map(([name]) => name);
    if (moved.length) throw new Refused(`the static variables of the C code are somewhere else in the assembly: ${moved}`);
    const machines = [], runs = [];
    let count = 0;
    for (const plain of run(modules[0], name, m => prepare(m, ...values), decisions => new Twin(modules[0], decisions))) {
        machines.push([subject + "_C", plain]);
        let ways = 0;
        for (const assembly of run(modules[1], name, m => prepare(m, ...values), decisions => new Twin(modules[1], decisions, plain))) {
            machines.push([subject, assembly]);
            ways++;
            const statements = [...compare(plain, assembly)].map(pair => [assembly.premises(), ...pair, []]);
            for (const statement of statements) if (!proven(statement, PROVEN)) throw new Refused(`the assembly has another result: ${statement[1]} instead of ${statement[2]}`.slice(0, 300));
            count += statements.length;
            // A result that is wrong for a single input has to be refused.
            assembly.example(BitVecVal(0, 32));
            assembly.rehearsals = [{ values: new Map(assembly.values(assembly.premises(), ...statements.flatMap(([, a, b]) => [a, b]))) }];
            checkDoubt(random.one(statements), assembly);
            const values = rehearsal(assembly);
            runs.push(recorded(plain, subject + "_C", values), recorded(assembly, subject, values));
        }
        if (!ways) throw new Refused("nothing was compared");
    }
    return { count, machines, runs };
}

/** prepare(machine, ...values) puts the inputs of the function with its name into memory, tells what is known about them, and
 * returns the arguments. */
function pair(subject, cases, prepare) {
    PAIRS.push(...cases.map(values => ({ subject, name: prepare.name, prepare, values })));
}

function pointer(machine, name) {
    machine.pointers.add(name);
    return machine.unknown(name, 32);
}

const startOf = (machine, name) => machine.module.variables.get(name).start;

/* ---- Wrong assembly ---- */

const READS = "the assembly reads something else", WRITES = "the assembly writes more or less", RESULT = "the assembly has another result";

function mistake(m, fault) {
    m.write(IN, [m.unknown("x", 64)], 64);
    m.elsewhere = new Set(["table"]);
    if (fault > 12) m.sizes = { table: 4 * 257 };
    return [IN, pointer(m, "out"), m.unknown("table", 32), fault];
}

[null, READS, READS, WRITES, WRITES, WRITES, RESULT, RESULT, "only one version writes", RESULT, RESULT, null, RESULT, null, READS].forEach((reason, fault) =>
    FAULTS.push({ reason, subject: "MISTAKES", name: "mistake", prepare: mistake, values: [fault] }));
FAULTS.push({ reason: "somewhere else in the assembly: first,second", subject: "MOVED", name: "set", prepare: m => [m.unknown("x", 32)], values: [] });

/* ---- zlib-reader.c ---- */

const TABLES = [["tokens", 64, 11], ["distance_table", 32, 8], ["size_table", 32, 7]];

// The entries of a table a second time, behind the first ones
pair("IN_ZLIB", TABLES.flatMap(([, , most], table) => many(most, bits => [table, bits])), function twice(m, table, bits) {
    const [name, size] = TABLES[table];
    m.write(startOf(m, name), many(1 << bits, i => m.unknown(`entry${i}`, size)), size);
    return [table, bits];
});

/* What the tables contain, see TOKEN_RIGHT, LITLEN_RIGHT and DISTANCE_FIRST there */
const field = (x, start, bits) => LShR(x, start).and((1n << BigInt(bits)) - 1n), isLess = (x, limit) => ULE(x, limit);
const flag = (x, bit) => field(x, bit, 1).eq(1), none = (x, bit) => field(x, bit, 1).eq(0);
const usualToken = x => And(none(x, 6), isLess(field(x, 0, 6), 24), field(x, 8, 5).ne(0), Or(flag(x, 7), LShR(x, 48).ne(0)));

pair("IN_ZLIB", [[0], [1]], function token_step(m, more) {
    m.contents = { tokens: (x, bytes) => bytes === 8 ? usualToken(x) : BoolVal(true) };
    m.write(IN, [m.unknown("bits", 64), m.unknown("have", 64)], 64);
    m.write(IN + 24, [m.unknown("in", 32), pointer(m, "out")], 32);
    return [IN, more];
});

const lengthAlone = (least, most) => x => And(flag(x, 6), isLess(field(x, 0, 6), 16), isLess(BitVecVal(least, 64), LShR(x, 48)), isLess(LShR(x, 48).add(field(x, 16, 16)), most));
// Rare tokens, and which distances follow
const rareTokens = {
    // The codeword goes on in the second table, or it's the end of the block, or none.
    long: [x => And(flag(x, 6), LShR(x, 48).eq(0), field(x, 8, 2).eq(2), isLess(field(x, 32, 5), 4), isLess(field(x, 16, 16), 294 - 16)), "none"],
    other: [x => And(flag(x, 6), LShR(x, 48).eq(0), field(x, 8, 2).ne(2), isLess(field(x, 0, 6), 11)), "none"],
    // A length alone, up to the copy
    length: [lengthAlone(3, 258), "none"],
    // And the copies: short ones, and up to six passes of both loops for long ones. All others are repetitions.
    short: [lengthAlone(3, 32), "any"],
    far: [lengthAlone(33, 258), "far"],
    near: [lengthAlone(33, 100), "near"],
};
const distances = {
    none: x => flag(x, 7),
    any: x => And(field(x, 13, 15).ne(0), isLess(field(x, 28, 4), 13)),
    far: x => And(isLess(BitVecVal(16, 32), field(x, 13, 15)), isLess(field(x, 28, 4), 13)),
    near: x => And(field(x, 13, 15).ne(0), isLess(field(x, 13, 15), 15), isLess(field(x, 28, 4), 2)),
};
const distanceRight = (x, most, kind) => And(none(x, 6), isLess(field(x, 0, 6), most), distances[kind](x));
const contentsFor = kind => ({
    // The places of a pick() are less than 16.
    repeated: x => x.and(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0n).eq(0),
    litlen_more: x => And(none(x, 6), isLess(field(x, 0, 6), 11), Or(flag(x, 31), flag(x, 7), And(isLess(BitVecVal(3, 32), LShR(x, 18)), isLess(LShR(x, 18).add(field(x, 13, 5)), 258)))),
    distance_table: x => Or(distanceRight(x, 21, kind), And(flag(x, 6), field(x, 0, 6).eq(8), isLess(field(x, 8, 5), 7), isLess(LShR(x, 16), 146 - 128))),
    distance_more: x => distanceRight(x, 20, kind),
    steps: x => And(isLess(BitVecVal(9, 8), x), isLess(x, 16)),
});

// One round of read_tokens() or read_first_tokens(), which has four tokens. The usual ones have a length. A rare one ends
// the round. It is in this place, or there is none. What follows is the same code for each place. Behind two single bytes,
// there can be another round.
const TOKENS = [0, 1].flatMap(first => [...["short", "far", "near"].map(kind => [first, 0, kind, 1, 0]), [first, 1, "long", 3, 0], [first, 0, "other", 1, 1],
    ...many(4, place => [first, place, "length", 1, 0]), [first, 4, "length", 1, 0], [first, 4, "length", 0, 0]]);
pair("IN_ZLIB", TOKENS, function token_loop(m, first, place, kind, more, isKept) {
    const [rare, distances] = rareTokens[kind];
    let count = 0;
    m.contents = { ...contentsFor(distances), // A vector of its bytes isn't a look-up.
        tokens: (x, bytes) => bytes === 8 ? (count++ === place ? rare : usualToken)(x) : BoolVal(true) };
    m.streams = new Set(["in"]);
    // Here the output goes on. There is memory behind it.
    const out = pointer(m, "out"), used = m.unknown("used", 3), done = m.unknown("done", 32), most = 1 << 28;
    m.known.push(ULE(done, most), ULE(done.add(FIRST), out), ULE(out, ALL - 1024));
    // The input is an object in memory, and the limit is a place in it.
    const start = m.unknown("in", 32), limit = m.unknown("limit", 32);
    m.known.push(UGE(start, FIRST), ULE(start, ALL - most - 64), ULE(limit, most));
    m.write(IN + 24, [start, out, ZeroExt(29, used)], 32);
    return [IN, limit, done, m.unknown("last", 32), first, more, isKept];
});

/* ---- jpeg-lanes.h ---- */

const ROUNDS = 48, TABLE = 4096;

pair("IN_LANES", [[]], function word(m) {
    m.inside = new Set(["lane_bytes"]);
    return [m.unknown("place", 32), OUT];
});

// One round or two. All others are repetitions: the round in front of a round leaves its table in a variable.
//
// With narrow tables, the assembly starts a round before it knows that there is one. So after the last round, it has looked
// up once more, in vain, and lane_before has something else. Only lanes_full() needs that, for a turn that has stopped earlier.
//
// The order of what different lanes do is not the same in both versions. That makes no difference, because each lane writes to
// its own place, which nothing in here reads: a turn starts only if there is room for all that it can find in front of the list
// of the next lane, see lane_room. Only idle lanes share a place, see lane_rests(). They all write the same there.
pair("IN_LANES", [[47, 0], [46, 0], [47, 1], [46, 1]], function turn(m, round, wide) {
    m.write(startOf(m, "lane_x"), many(4, i => m.unknown(`x${i}`, 64)), 64);
    m.numbersOfPlaces = new Set(many(4, i => `to${i}`));
    m.write(startOf(m, "lane_to"), many(4, i => m.unknown(`to${i}`, 32)), 32);
    // The memory of all lanes
    m.streams = new Set(["lists", "slots"]);
    for (const name of m.streams) m.write(startOf(m, "lane_" + name), [m.unknown(name, 32)], 32);
    const steps = m.unknown("steps", 32);
    m.write(startOf(m, "lane_steps"), [steps], 32);
    m.elsewhere = new Set(["steps"]);
    const size = wide ? 16 : 4; // of an entry, see ENTRIES()
    m.sizes = { steps: 8 * TABLE * size };
    m.inside = new Set(["lane_bytes"]);
    m.unused = returned => Number(returned) === ROUNDS ? ["lane_before"] : [];
    // Masks have only the bits of lane_shifts(), PLAIN and LEFT_MASK, see lanes_ready(). A step with 32 bits drops less than 64
    // bits of the data.
    const masks = wide ? 8191n << 32n | 1n << 15n | 127n : 255n | 127n << 8n | 1n << 23n;
    m.contents = { lane_masks: x => x.and(~masks).eq(0), ...wide ? {} : { steps: x => ULT(x, 64 << 24) } };
    // The mask of its last round is still in the number of a lane, so the assembly can set these bits again. The place in the
    // data is in 19 bits. In front of it is more than a turn reads, see DATA_MARGIN.
    if (!wide) {
        for (let i = 0; i < 4; i++) {
            const x = BitVec(`x${i}`, 64), address = Extract(31, 0, LShR(x, 15)).and(255).mul(8).add(startOf(m, "lane_masks"));
            const mask = term(join(m.fetch(address, 8)), 64);
            m.known.push(x.and(mask).eq(mask), UGE(x, 448n << 24n), ULT(x, 1n << 43n));
        }
    }
    m.tables = {
        /** What lanes_ready() puts into lane_tables: steps_of() for the kind and for 1, which the C code calls itself.
         * checkSources() looks at that. */
        lane_tables(index, count) {
            if (count !== 8 || !m.surely(index.and(7), BitVecVal(0, 32))) throw new Refused("it reads parts of an address");
            const byte = address => ZeroExt(24, byteOf(m.fetch(address, 1)[0])), number = LShR(index, 3).and(63), kind = LShR(index, 9).and(3);
            const part = byte(number.add(startOf(m, "lane_part"))), [tables] = m.read(startOf(m, "part_tables"), 1, 32);
            const first = byte(tables.add(startOf(m, "lanes")).add(part.and(15))).and(1).mul(4);
            const table = kind => steps.add(first.add(kind).mul(TABLE * size));
            return split(Concat(table(1), table(kind)), 8);
        },
    };
    m.apart = true;
    return [round, wide];
});

/* ---- jpeg-coefficients.h ---- */

pair("IN_COEFFICIENTS", [[]], function few_drop(m) {
    m.write(IN, [m.unknown("word", 64), m.unknown("drop", 64)], 64);
    return [IN];
});

pair("IN_COEFFICIENTS", [[0], [1]], function few_look(m, first) {
    m.write(IN, [m.unknown("word", 64), m.unknown("sum", 64)], 64);
    return [IN, m.unknown("table", 32), first];
});

/* ---- vp8l-symbols.c ---- */

pair("IN_SYMBOLS", [[]], function second_entry(m) {
    return ["tables", "place", "entries"].map(name => m.unknown(name, 32));
});

// The pixels are a block of malloc(), so they start at a multiple of 4.
pair("IN_SYMBOLS", [[]], function pixel_start(m) {
    return [m.unknown("p", 32), Concat(m.unknown("pixels", 30), BitVecVal(0, 2))];
});

/* ---- Everything ---- */

/** The names of the macros and functions that exist twice in a source, or that have assembly */
function versions(text) {
    const lines = text.split("\n"), found = new Set(), isStart = line => /^(#define \w|(?!PROMISE\b)\w+\()/.test(line);
    const around = i => {
        while (i && lines[i - 1].endsWith("\\")) i--;
        while (i && !isStart(lines[i])) i--;
        return /^(?:#define )?(\w+)/.exec(lines[i])[1];
    };
    for (const [i, line] of lines.entries()) {
        if (line.includes("__asm") || /\basm\b *(volatile)?\b *\(/.test(line)) found.add(around(i));
        else if (/^# *(el)?if.*(__has_feature|__SANITIZE_)/.test(line)) {
            // The names in front of #else, and those behind it
            const names = [new Set()];
            for (let depth = 1, end = i + 1; depth; end++) {
                const name = /^#define (\w+)|^(?!PROMISE\b)(\w+)\(/.exec(lines[end]);
                if (depth === 1 && /^# *el/.test(lines[end])) names.push(new Set());
                else if (name) names.at(-1).add(name[1] ?? name[2]);
                if (/^# *if/.test(lines[end])) depth++;
                if (/^# *endif/.test(lines[end])) depth--;
            }
            const both = names.length > 1 ? names.reduce((a, b) => a.intersection(b)) : new Set();
            for (const name of both.size ? both : [around(i)]) found.add(name);
        }
    }
    return [...found].sort();
}

/** All places with two versions have to be in VERSIONS. twins.c repeats two macros. And turn() relies on what is in the tables of
 * the lanes. */
function checkSources() {
    const root = path(import.meta.dirname, ".."), text = name => readFileSync(path(root, name), "utf8");
    for (const name of ["DROP", "SKIP"]) {
        const [macro] = new RegExp(`^#define ${name}\\(.*$`, "m").exec(text("test/twins.c"));
        if (!text("zlib-reader.c").split("\n").includes(macro)) stop(`zlib-reader.c has another ${name} than twins.c`);
    }
    for (const line of ["return lane_steps + ENTRIES(((lanes.tables[part & 15] & 1) * 4 + kind) * TABLE);",
        "lane_tables[kind * 64 + n] = (LaneTables) { (uint32_t) (uintptr_t) steps_of(part, kind), (uint32_t) (uintptr_t) steps_of(part, 1) };",
        "const int part = lane_part[n] = n % lanes.parts;", "if (round < ROUNDS)\n\t\t\tlanes_full(round++);",
        "narrow_rounds(int round)\n{\n\treturn lanes_rounds(round, 0);", "wide_rounds(int round)\n{\n\treturn lanes_rounds(round, 1);", "ROUNDS = 48,", "DATA_MARGIN = 512,"]) {
        if (![text("jpeg-lanes.h"), text("jpeg-steps.h")].some(source => source.includes(line))) stop(`jpeg-lanes.h has to have this for turn(): ${line}`);
    }
    const files = globSync("**/*.[ch]", { cwd: root }).filter(file => !/^(test|proofs|build)\//.test(file)).sort();
    const found = Object.fromEntries(files.map(file => [file, versions(text(file))]).filter(([, names]) => names.length));
    if (JSON.stringify(found) !== JSON.stringify(VERSIONS)) stop(`The sources have other places with two versions than twins.mjs knows: ${JSON.stringify(found)}`);
}

/** One comparison in a thread of its own: either why it's refused, or how many results are the same, the runs for replay.mjs,
 * and the ways that it has seen */
export function work({ kind, number }, directory) {
    const job = (kind === "fault" ? FAULTS : PAIRS)[number];
    useDirectory(directory);
    random.seed(`${job.subject} ${job.name} ${job.values}`);
    forget();
    PROVEN.clear();
    try {
        const { count, machines, runs } = provePair(job);
        return { count, runs, ways: machines.flatMap(([subject, machine]) => waysOf(subject, [machine])) };
    } catch (reason) {
        if (reason instanceof WebAssembly.RuntimeError) throw reason; // z3 has no memory left, for example.
        return { refused: reason instanceof Refused || reason instanceof Stuck ? reason.message : reason.stack };
    }
}

async function main([directory]) {
    checkSources();
    if (directory === "--sources") return;
    useDirectory(directory);
    const all = (kind, jobs) => answers(import.meta.url, jobs.map((_, number) => ({ kind, number })), directory);
    for await (const [number, { refused }] of all("fault", FAULTS)) {
        const job = FAULTS[number];
        if (job.reason === null ? refused : !refused?.includes(job.reason)) stop(`${job.name}(${job.values}) should give "${job.reason ?? "no mistake"}", but the answer was ${refused ?? "that it is right"}`);
    }
    console.log(`${FAULTS.filter(({ reason }) => reason !== null).length} mistakes in assembly are noticed.`);
    const ways = [], runs = [], same = new Map();
    let failed = false;
    for await (const [number, { count, refused, runs: more, ways: seen }] of all("pair", PAIRS)) {
        const job = PAIRS[number];
        if (refused) {
            console.log(`${job.name}(${job.values}): ${refused}`);
            failed = true;
        } else {
            same.set(job.name, (same.get(job.name) ?? 0) + count);
            runs.push(...more);
            ways.push(...seen);
        }
    }
    for (const [name, count] of same) console.log(`${name}: ${count} results are the same`);
    for (const [name, others] of Map.groupBy(unseen(ways).filter(([name, , subject]) => !(subject.endsWith("_C") && MORE_IN_C.includes(name))), ([name]) => name)) {
        if (others.length <= (PARTLY[name] ?? 0)) continue;
        for (const [, way] of others) console.log(`${name}: nothing goes where this is ${way}`.slice(0, 300));
        failed = true;
    }
    writeFileSync(`${directory}/runs.json`, JSON.stringify(runs));
    process.exitCode = failed ? 1 : 0;
}

if (import.meta.main) await main(process.argv.slice(2));
