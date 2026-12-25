"""Prove for all samples that functions of the package compute what
formulas.py says.

    prove.py DIRECTORY [NAME...]
    prove.py --subjects [NAME...]    which subjects of kernels.c this needs

The directory has these as text, from wasm-dis, and maps of their static
variables, from the linker. A proof is about the compiled code, for the sizes
used here. It shows that

- every result is what its formula says, for all inputs,
- there is a formula for each byte that the function writes, except for those
  which formulas.py calls scratch. So it writes nowhere else,
- it reads only inputs, constants, and what formulas.py calls a margin, on which
  nothing depends,
- all proofs of a function together go each way at each branch. So sizes only
  decide how often the same steps are repeated.

What makes this trustworthy:

- faults.py has wrong functions and wrong formulas. They are refused first.
- In every proof, a formula which is wrong for a single input is refused, too.
- The numbers from the formulas for some inputs go to runs.json. replay.mjs then
  checks that a real engine gets the same, and changes nothing else in memory.
- terms.py and instructions.py check how symbolic.py treats each instruction.

Where a definition has real numbers, reals.py proves how far away from them a
result can be, instead of z3. The examples then have to be as near as it says.

twins.py uses this file, too, to compare assembly with C code.

prove.sh keeps proven.json. Proofs in there aren't repeated as long as the
compiled code of their subject, all formulas and these tools stay the same.
"""
import collections
import fnmatch
import hashlib
import itertools
import json
import math
import multiprocessing
import os
import random
import sys
import time
import z3
import formulas
from faults import FAULTS, UNSEEN
from formulas import NEVER, PROOFS, RELIES
from instructions import KNOWN
from reals import Meaning, Near, Unclear
from symbolic import BOUNDS, REALS, SPANS, Machine, Module, constant, join, most, run, span, term

LIMIT = 100_000_000  # steps of z3 for each question: a minute or so, 6 times what the hardest one needs
SHORT_LIMIT = 3_000_000  # when the answer should be easy

CALCULATIONS = {z3.Z3_OP_BADD, z3.Z3_OP_BSUB, z3.Z3_OP_BMUL, z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR}
ONLY_BITS = z3.Probe('is-qfbv')
NORMAL, VARIABLES, HARD = {}, {}, {}


class Refused(Exception):
    """Why something is no proof"""


# ---- Terms ----

def normal(term):
    """Polynomials that are equal get the same form."""
    return z3.simplify(term, som=True, sort_sums=True)


def normal_id(term):
    if term.get_id() not in NORMAL:
        NORMAL[term.get_id()] = term, normal(term)
    return NORMAL[term.get_id()][1].get_id()


def parts_of(term, enter=lambda part: True):
    """A term and what it consists of, without what is inside of parts that
    should not be entered"""
    seen, todo = set(), [term]
    while todo:
        part = todo.pop()
        if part.get_id() not in seen:
            seen.add(part.get_id())
            yield part
            if enter(part):
                todo += part.children()


def variables_of(*terms):
    found = {}
    for whole in terms:
        if whole.get_id() not in VARIABLES:
            VARIABLES[whole.get_id()] = whole, {x.decl().name(): x for x in parts_of(whole)
                                                if z3.is_const(x) and x.decl().kind() == z3.Z3_OP_UNINTERPRETED}
        found.update(VARIABLES[whole.get_id()][1])
    return found


def by_name(values):
    return {x.decl().name(): (x, value) for x, value in values}


def values_in(values, *terms):
    """The values of the variables that some terms have"""
    return [values[name] for name in variables_of(*terms) if name in values]


def numbers(terms, values):
    """What terms are for these values of variables"""
    different, found = {x.get_id(): x for x in terms}, {}
    while different:
        # Many at once, because they often have parts in common. But a very large
        # number takes long, too.
        some, size = {}, 8
        while different and size < 8000:
            key, x = different.popitem()
            some[key], size = x, size + x.size()
        number = constant(z3.simplify(z3.substitute(z3.Concat(*some.values(), z3.BitVecVal(0, 8)), *values)))
        for key, x in some.items():
            size -= x.size()
            found[key] = number >> size & (1 << x.size()) - 1
    return [found[x.get_id()] for x in terms]


def bytes_of(parts, values):
    """The same for bytes of symbolic.py, most of which can be numbers already"""
    found = iter(numbers([term(join([part]), 8) for part in parts if not isinstance(part, int)], values))
    return [part if isinstance(part, int) else next(found) for part in parts]


# ---- Questions for the solver ----

def anything_like(x):
    """A variable for any number in the range of a term"""
    variable = z3.FreshConst(x.sort())
    if z3.is_bv(x):
        SPANS[variable.get_id()], BOUNDS[variable.get_id()] = (variable, span(x)), (variable, most(x))
    return variable


def without_results(term, before):
    """A term with any numbers instead of earlier results. before: what an
    earlier result depends on, the result, and a variable for it"""
    names = variables_of(term).keys()
    return z3.substitute(term, *((result, variable) for needs, result, variable in before if needs <= names))


def in_range(variable):
    low, high = span(variable)
    return z3.And(variable >= low, variable <= high, z3.ULE(variable, most(variable)))


def different(a, b):
    """The condition that two terms differ. What is calculated in both of them
    can be any number in its range: this is more than necessary, but simple."""
    found = [{x.get_id(): normal_id(x) for x in parts_of(term) if x.decl().kind() in CALCULATIONS} for term in (a, b)]
    common, variables, results = {*found[0].values()} & {*found[1].values()}, {}, []
    for term, ids in zip((a, b), found):
        replaced = []
        for x in parts_of(term, lambda part: ids.get(part.get_id()) not in common):
            if ids.get(x.get_id()) in common:
                if ids[x.get_id()] not in variables:
                    variables[ids[x.get_id()]] = anything_like(x)
                replaced.append((x, variables[ids[x.get_id()]]))
        results.append(z3.substitute(term, *replaced))
    return z3.And(*map(in_range, variables.values()), results[0] != results[1])


def without_floats(goal):
    """The goal with any bits instead of those that are calculated with floats.
    If that has no solution, the goal has none."""
    goal = normal(goal)  # The same calculation has to get the same bits.
    if ONLY_BITS(goal):
        return goal
    is_float = lambda x: z3.is_fp(x) or z3.is_fprm(x)
    unknown = [x for x in parts_of(goal, lambda x: not any(map(is_float, x.children()))) if any(map(is_float, x.children()))]
    return z3.substitute(goal, *((x, z3.FreshConst(x.sort())) for x in unknown))


def renamed(goal):
    """The goal with numbered variables, so that similar ones become equal. The
    names have their types, so the text of a goal says everything about it."""
    return z3.substitute(goal, *((x, z3.Const(f'{x.sort()} {i}', x.sort())) for i, x in enumerate(variables_of(goal).values())))


def conditions_of(path):
    """All that has to be true together"""
    return [x for part in path.children() for x in conditions_of(part)] if z3.is_and(path) else [path]


def ask(goal, limit):
    """What the solver says about a goal. All proofs share those without any
    solution that took many steps."""
    text = goal.sexpr() if limit > SHORT_LIMIT else None
    if text and text in HARD:
        return z3.unsat
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', limit)
    solver.add(goal)
    found = solver.check()
    if text and found == z3.unsat:
        HARD[text] = True
    return found


def proven(statement, known, limit=LIMIT):
    """Whether a result is what its formula says. known: goals without any
    solution, which prove something. This gets the new one."""
    path, result, formula, before = statement
    whole = z3.And(path, result == formula)
    if whole in known or z3.is_true(normal(result == formula)):
        return True
    # Prove more than necessary first: for any value of earlier results, and
    # only with those conditions that are about nothing else.
    here, *some = [without_results(x, before) for x in (path, result, formula)]
    variables = variables_of(*some)
    ranges = [in_range(x) for x in variables.values() if z3.is_bv(x)]
    about = [x for x in conditions_of(path) if variables_of(x).keys() <= variables.keys()]
    differ = different(*some)
    alone, usual, plain, exact = (z3.And(*about), differ), (here, differ), (here, some[0] != some[1]), (path, result != formula)
    # What is hard in the first way is often the same for many results. So this
    # has as many steps as the others, when none of them is easy.
    asked = {}
    for steps, ways in ((min(SHORT_LIMIT, limit), (alone, usual)), (limit, (alone, usual, plain, exact))):
        for way, wrong in ways:
            goal = renamed(normal(without_floats(z3.And(*ranges, way, wrong))))
            if asked.get(goal, 0) >= steps:
                continue
            found = z3.unsat if goal in known else ask(goal, steps)
            if found == z3.unsat:
                known.update((goal, whole))
                return True
            asked[goal] = steps if found == z3.unknown else LIMIT
    return False


def example_against(statement):
    """Inputs for which the formula is wrong"""
    path, result, formula, _ = statement
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', LIMIT)
    solver.add(without_floats(z3.And(path, result != formula)))
    if solver.check() != z3.sat:
        return 'some input, which z3 did not find'
    model = solver.model()
    values = {name: model.eval(x, model_completion=True) for name, x in variables_of(result, formula).items()}
    return ', '.join(f'{name} = {value}' for name, value in values.items() if constant(value)) or 'zeros'


# ---- Numbers for a run ----

class Recorder(Machine):
    """A run that remembers how it has started"""

    def call(self, name, *arguments):
        if self.local is None:
            self.start = name[1:], arguments, dict(self.memory)
        return super().call(name, *arguments)

    def at_first(self, address):
        return self.start[2].get(address, self.untouched(address))


def is_met(condition, values):
    return z3.is_true(z3.simplify(z3.substitute(condition, *values)))


def equations(condition):
    """Those that have to be true wherever a condition holds, in its simple form"""
    return [x for x in conditions_of(z3.simplify(condition)) if z3.is_eq(x)]


def tries(values, wanted):
    """These values, and then the same with some variables changed so that they are
    equal to what this way wants. Some code looks at whether a result is what
    was there before."""
    yield values
    result = by_name(values)
    for condition in wanted:
        for x, other in itertools.permutations(condition.children()):
            if x.decl().name() in result and x.decl().name() not in variables_of(other):
                result[x.decl().name()] = x, z3.simplify(z3.substitute(other, *values))
                break
    yield [*result.values()]


def inputs_for(path, variables, count):
    """Up to so many times values which lead this way through the function. The
    first ones are special numbers. There are none if it's impossible to get here."""
    found, wanted = [], equations(path)
    for i in range(100 * count):
        special = i % 100 < 50 and len(found) < 2
        values = [(x, z3.BitVecVal(random.choice((0, 1, (1 << x.size() - 1) - 1, 1 << x.size() - 1, -1)) if special else
                                   random.getrandbits(x.size()), x.size())) for x in variables]
        found += itertools.islice((x for x in tries(values, wanted) if is_met(path, x)), 1)
        if len(found) == count or i >= 20 and not found:
            break
    if found:
        return found
    solver = z3.Solver()
    solver.set('rlimit', LIMIT)
    solver.add(path)
    answer = solver.check()
    if answer == z3.unknown:
        raise Refused('nobody knows whether this way is possible')
    return [[(x, solver.model().eval(x, model_completion=True)) for x in variables]] if answer == z3.sat else []


def examples_for(machine, variables, count):
    """The same with the numbers that a proof has chosen. Others stay random."""
    found, assumed, wanted = [], z3.And(*machine.assumed), equations(machine.condition())
    is_right = lambda values: all(x.holds(numbers(x.terms(), values)) for x in machine.assumptions) and is_met(assumed, values)
    for _ in range(100 * count):
        chosen = machine.choose()
        values = [(x, z3.BitVecVal(chosen.get(x.decl().name(), random.getrandbits(x.size())), x.size())) for x in variables]
        if not is_right(values):
            raise Refused('an example is not what the proof assumes')
        found += itertools.islice((x for x in tries(values, wanted) if is_met(machine.condition(), x) and is_right(x)), 1)
        if len(found) == count:
            break
    if machine.assumptions and not found:
        # Only the simple assumptions can show that it's impossible to get here.
        if not inputs_for(machine.condition(), variables, 1):
            return []
        raise Refused('no example leads here')
    return found or inputs_for(machine.condition(), variables, 1)


def rehearse(machine, count=4):
    """Some values for the inputs of a run, with what is in memory after it"""
    machine.rehearsals = []
    addresses = sorted(machine.written.difference(machine.module.stack))
    results, returned = [machine.memory[i] for i in addresses], [] if machine.returned is None else [machine.returned]
    path = machine.condition()
    inputs = [part[0] for part in (*map(machine.at_first, machine.given | machine.wanted), *results) if isinstance(part, tuple)]
    inputs += [x for x in machine.start[1] if not isinstance(x, int)]
    variables = variables_of(path, *inputs, *returned).values()
    if machine.assumptions and not machine.choose:
        raise Refused('nobody says which numbers are examples')
    if not variables:
        count = 1
    for values in examples_for(machine, variables, count) if machine.choose else inputs_for(path, variables, count):
        machine.rehearsals.append((by_name(values), dict(zip(addresses, bytes_of(results, values))), *(numbers(returned, values) or [None])))


def recorded(machine, subject):
    """The same for replay.mjs, if the whole function was executed"""
    if not machine.is_real:
        return
    name, arguments, _ = machine.start
    stack = machine.module.stack
    addresses = sorted((machine.given | machine.wanted).difference(machine.module.constants, stack))
    before = [machine.at_first(i) for i in addresses]
    arguments = [term(x, 32) for x in arguments]
    # What nobody looks at can have something that was on the stack before.
    old = {f'memory {i}' for i in stack}
    open_ones = [i for i in sorted(machine.leftovers & machine.written)
                 if isinstance(machine.memory[i], tuple) and not old.isdisjoint(variables_of(machine.memory[i][0]))]
    for values, after, returned in machine.rehearsals:
        yield {'subject': subject, 'name': name, 'arguments': numbers(arguments, values.values()), 'stack': [stack.start, stack.stop],
               'before': [*zip(addresses, bytes_of(before, values.values()))], 'after': [*after.items()], 'open': open_ones, 'returned': returned}


# ---- Proofs ----

def named(module, addresses):
    """Addresses in words"""
    places = {0: 'address 0', **{place.start: name for name, place in module.variables.items()}}
    places |= {getattr(formulas, name): name for name in ('IN', 'ABOVE', 'MORE', 'OUT', 'LAST')}
    words = [f'{places[start]} + {i - start}' for i in sorted(addresses)[:5] for start in [max(x for x in places if x <= i)]]
    return ', '.join(words) + (f' and {len(addresses) - 5} more' if len(addresses) > 5 else '')


def check_reads(machine):
    """The code reads only what it may read, and all branches depend on that.
    symbolic.py knows what each instruction does."""
    module = machine.module
    if machine.used - KNOWN:
        raise Refused(f'instructions.py has no definition of {", ".join(machine.used - KNOWN)}')
    strange = machine.strange(machine.wanted).difference(module.stack)
    if strange:
        raise Refused(f'it reads {named(module, strange)}, which is no input')
    if any(name.startswith('memory ') for name in variables_of(z3.And(*machine.path))):
        raise Refused('a branch depends on something that is no input')


class Coverage:
    """Which results of a run have a statement about them. Changing one of them
    has to make a statement wrong, for the numbers of a rehearsal. A formula may
    only have results which had such a statement before."""

    def __init__(self, machine):
        self.machine, self.covered = machine, set()
        self.results = {f'result {i}': i for i in machine.written.difference(machine.module.stack, machine.leftovers)}
        machine.memory.update((i, (z3.BitVec(name, 8), 0)) for name, i in self.results.items())
        if machine.returned is not None:
            self.results['returned'] = None
            machine.returned = z3.BitVec('returned', 32)

    def add(self, result, formula):
        if isinstance(result, Near):
            if result.error > 64:
                raise Refused('this allows too many results')
            result, *others = result.terms()
        else:
            others = [formula]
        if any(name in self.results and name not in self.covered for name in variables_of(*others)):
            raise Refused('a formula has a result which nothing has proven before')
        variables = variables_of(result)
        for values, after, returned in self.machine.rehearsals:
            inputs = values_in(values, result)
            found = {name: z3.BitVecVal(returned if name == 'returned' else after[self.results[name]], x.size())
                     for name, x in variables.items() if name in self.results}
            value = lambda numbers: z3.simplify(z3.substitute(result, *inputs, *((variables[name], x) for name, x in numbers.items())))
            usual = value(found)
            self.covered.update(name for name, x in found.items() if name not in self.covered and
                                not value({**found, name: z3.simplify(x ^ 128)}).eq(usual))

    def finish(self):
        missing = self.results.keys() - self.covered
        if missing:
            raise Refused('nothing says what {} should be'.format(
                'it returns' if 'returned' in missing else named(self.machine.module, [self.results[name] for name in missing])))


def check_writes(f, case, groups):
    """Go through the statements again, with unknown results."""
    groups, coverage = iter(groups), []

    def execute(*_):
        for machine in next(groups):
            if machine.rehearsals:
                coverage.append(Coverage(machine))
                yield machine

    for result, formula in statements(f(execute, *case)):
        if coverage:
            coverage[-1].add(result, formula)
    for x in coverage:
        x.finish()


def statements(results):
    """Pairs of results and formulas. A condition has to be true, and Near()
    has everything in itself."""
    for x in results:
        yield (x, z3.BoolVal(True)) if z3.is_bool(x) else (x, None) if isinstance(x, Near) else x


def check_near(near, machine, known):
    """A result may not be further away from a real number than the proof says.
    Returns the largest distance."""
    certain = lambda claim: proven((machine.condition(), claim, z3.BoolVal(True), []), known)
    try:
        if machine.meanings is None:
            machine.meanings = Meaning([pair for x in machine.assumptions for pair in x.known])
        most = near.largest_error(machine.meanings, certain)
    except Unclear as reason:
        raise Refused(f'nobody knows how large the error can be: {reason}')
    if most > near.error:
        raise Refused(f'can be wrong by {float(most):.4f}, not only by {float(near.error):.4f}')
    return most


def check_examples(claims, values):
    """The solver and reals.py have to be right about numbers. claims: all results
    of a run, each with its number, and with its formula or its largest error"""
    exact = [(i, result == formula) for i, result, formula in claims if not isinstance(result, Near)]
    if not is_met(z3.And(*(claim for _, claim in exact)), values):
        raise Refused(f'result {next(i for i, claim in exact if not is_met(claim, values))} is not what the solver says')
    near = [(i, result, most, result.terms()) for i, result, most in claims if isinstance(result, Near)]
    found = iter(numbers([x for *_, terms in near for x in terms], values))
    for i, result, most, terms in near:
        if result.error_for([next(found) for _ in terms]) > most:
            raise Refused(f'result {i} is further away from its formula than reals.py says')


def check_doubt(statement, machine):
    """The solver has to refuse a formula which is wrong for one input only."""
    path, result, formula, before = statement
    here = z3.And(*(x == value for x, value in values_in(random.choice(machine.rehearsals)[0], path, result, formula)))
    wrong = z3.And(formula, z3.Not(here)) if z3.is_bool(formula) else z3.If(here, formula ^ 1, formula)
    if proven((path, result, wrong, before), set(), SHORT_LIMIT):
        raise Refused('the solver accepts a wrong formula, too')


def prove(module, f, case):
    """Returns the statements, and the machines after all runs."""
    groups, unfinished, known, proof = [], set(), set(), []

    def execute(prepare, name=f.__name__):
        group = []
        groups.append(group)
        unfinished.add(id(group))
        for machine in run(module, name, prepare, Recorder):
            machine.before, machine.meanings, machine.claims = [], None, []
            if machine.returned is not None:
                machine.returned = term(machine.returned, 32)
            check_reads(machine)
            rehearse(machine)
            group.append(machine)
            yield machine
        unfinished.remove(id(group))

    for result, formula in statements(f(execute, *case)):
        machine = groups[-1][-1] if groups else None
        if isinstance(result, Near):
            if machine.rehearsals:  # Without them, it's impossible to get here.
                machine.claims.append((len(proof), result, check_near(result, machine, known)))
            proof.append((None, machine))
            continue
        if machine and machine.assumptions:
            raise Refused('only reals.py knows what the proof assumes')
        statement = machine.condition() if machine else z3.BoolVal(True), result, formula, [*machine.before] if machine else []
        if not proven(statement, known):
            raise Refused(f'result {len(proof)} is wrong for {example_against(statement)}')
        if machine:
            machine.claims.append((len(proof), result, formula))
            if result.num_args():
                machine.before.append((variables_of(result).keys(), result, anything_like(result)))
        proof.append((statement, machine))
    if unfinished:
        raise Refused('there are more ways than those that it looks at')
    if not groups or not all(any(machine.rehearsals for machine in group) for group in groups):
        raise Refused('nothing was executed')
    for machine in itertools.chain(*groups):
        for values, _, _ in machine.rehearsals:
            check_examples(machine.claims, [*values.values()])
    checked = [x for x in proof if x[0] and x[1] and x[1].rehearsals]
    if checked:
        check_doubt(*random.choice(checked))
    return proof, groups


# ---- Everything ----

JOBS, MODULES = [], {}


def branches(module):
    """All instructions that decide where to go: their function, a number, the
    ways that need a proof, and what they depend on"""
    found = {}
    for function, body in module.functions.items():
        todo, sizes = [(body, 0)], {}
        while todo:
            items, i = todo.pop()
            if i == len(items):
                if items[:1] in (['local.set'], ['local.tee']):
                    # Forget everything about the variable that has changed.
                    sizes = {flag: size for flag, size in sizes.items() if items[1] not in (flag, size)}
                    if items[2][0] == 'i32.eqz' and size_in(items[2], sizes):
                        sizes[items[1]] = size_in(items[2], sizes)
                continue
            todo.append((items, i + 1))
            item = items[i]
            if not isinstance(item, list):
                continue
            todo.append((item, 0))
            if item[0] not in ('if', 'br_if', 'br_table'):
                continue
            ways = {x for x in item[1:] if isinstance(x, str)} if item[0] == 'br_table' else {True, False}
            parts = [x for x in item[1:] if isinstance(x, list) and x[0] != 'result']
            condition, after = (parts[0], parts[1][1:]) if item[0] == 'if' else (parts[-1], items[i + 1:])
            if after and after[0][0] in ('memory.copy', 'memory.fill') and after[0][-1] == ['local.get', size_in(condition, sizes)]:
                ways = {item[0] == 'if'}  # The other one only skips zero bytes.
            found[id(item)] = function, len(found), ways, condition
    return found


def size_in(condition, sizes):
    """The variable that a condition compares with zero. sizes has the ones that
    belong to flags."""
    while condition[0] == 'i32.eqz' or condition[0] == 'local.tee' and condition[2][0] == 'i32.eqz':
        condition = condition[-1]
    return sizes.get(condition[1], condition[1]) if condition[0] in ('local.tee', 'local.get') else None


def text_of(item):
    return item if isinstance(item, str) else f'({" ".join(map(text_of, item))})'


def check(number):
    """One proof: whether it's right, a line about it or numbers, the runs for
    replay.mjs, and the ways that it has seen"""
    name, subject, f, case = JOBS[number]
    random.seed(name)
    for cache in (NORMAL, VARIABLES, BOUNDS, SPANS, REALS):
        cache.clear()
    module, start = MODULES[subject], time.process_time()
    try:
        proof, groups = prove(module, f, case)
        machines = [machine for group in groups for machine in group]
        runs = [x for machine in machines for x in recorded(machine, subject)]
        check_writes(f, case, groups)
    except (Refused, ValueError) as reason:
        return number, False, f'{name}: {reason}'[:2000], [], set()
    places = branches(module)
    ways = {(subject, *places[item][:2], way) for machine in machines if machine.rehearsals for item, way in machine.ways if item in places}
    return number, True, (len(proof), time.process_time() - start), runs, ways


def unseen(ways):
    """The ways which no proof goes, at branches that some proof reaches. All
    other branches are behind one of these ways."""
    for subject in sorted({subject for subject, *_ in ways}):
        reached = {place for name, _, place, _ in ways if name == subject}
        for function, place, possible, condition in branches(MODULES[subject]).values():
            for way in sorted(possible) if place in reached else ():
                if (subject, function, place, way) not in ways:
                    yield function[1:], f'{way}: {text_of(condition)}'


def check_ways(ways):
    """Whether all proofs together go everywhere, and formulas.py names the other
    ways"""
    fine, used = True, set()
    for function, way in unseen(ways):
        known = {i for i, (names, pattern, _) in enumerate(NEVER) if function in names.split() and fnmatch.fnmatchcase(way, pattern)}
        used |= known
        if not known:
            print(f'{function}: no proof goes where this is {way}'[:300])
            fine = False
    for i, (names, pattern, _) in enumerate(NEVER):
        if i not in used:
            print(f'NEVER in formulas.py has {pattern} for {names}, but nothing like that is left.')
            fine = False
    return fine


def check_faults(pool):
    """Everything in faults.py has to have the right answer."""
    ways = set()
    for number, fine, answer, _, more in pool.imap(check, range(len(FAULTS)), 1):
        reason, job = FAULTS[number]
        if fine != (reason is None) or not fine and reason not in answer:
            sys.exit(f'faults.py says about {job[0]} "{reason or "this is right"}", but the answer was {answer}')
        ways |= more
    if not UNSEEN <= {name for name, _ in unseen(ways)}:
        sys.exit(f'{UNSEEN} in faults.py has a way that no proof goes, and nobody has noticed it')
    print(f'{sum(reason is not None for reason, _ in FAULTS)} wrong functions and formulas are refused.', flush=True)


def check_sources():
    """The code that some formulas rely on"""
    for name, file, text in RELIES:
        with open(os.path.join(os.path.dirname(__file__), '..', file)) as source:
            if ''.join(text.split()) not in ''.join(source.read().split()):
                sys.exit(f'{name} in formulas.py is only right if {file} has this: {text}')


class Proven:
    """What earlier runs have proven: for each proof, what that depended on, the
    numbers about it, and the ways that it has seen"""

    FAULTS = 'faults.py'

    def __init__(self, path, directory):
        here = os.path.dirname(os.path.abspath(__file__))
        self.path, self.entries, tools = path, {}, hashlib.sha256(f'{z3.get_full_version()} {sys.version}'.encode())
        for name in ('prove.py', 'formulas.py', 'symbolic.py', 'reals.py', 'instructions.py', 'faults.py', 'replay.mjs'):
            with open(os.path.join(here, name), 'rb') as file:
                tools.update(hashlib.sha256(file.read()).digest())
        self.tools, self.directory, self.keys = tools, directory, {}
        if path and os.path.exists(path):
            with open(path) as file:
                self.entries = json.load(file)

    def key(self, subject):
        if subject not in self.keys:
            key = self.tools.copy()
            for kind in ('wat', 'map'):
                with open(f'{self.directory}/{subject}.{kind}', 'rb') as file:
                    # The map has the paths of its files, which may be temporary.
                    key.update(hashlib.sha256(file.read().replace(self.directory.encode(), b'')).digest())
            self.keys[subject] = key.hexdigest()
        return self.keys[subject]

    def get(self, name, subject):
        """The numbers and ways if nothing has changed since then"""
        key, seconds, numbers, ways = self.entries.get(name, (None, 0, None, ()))
        return (numbers, {tuple(way) for way in ways}) if key == self.key(subject) else None

    def add(self, name, subject, seconds, numbers=None, ways=()):
        self.entries[name] = self.key(subject), seconds, numbers, [*ways]

    def seconds(self, name):
        """How long a proof took the last time"""
        return self.entries[name][1] if name in self.entries else math.inf

    def write(self):
        names = {self.FAULTS, *(name for name, *_ in PROOFS)}
        with open(f'{self.directory}/proven.json', 'w') as file:
            json.dump({name: entry for name, entry in self.entries.items() if name in names}, file)


def main():
    directory, *names = sys.argv[1:]
    proofs = [proof for proof in PROOFS if not names or proof[0] in names or proof[2].__name__ in names]
    if not proofs:
        sys.exit('There is no such proof.')
    if directory == '--subjects':
        print(*sorted({proof[1] for proof in proofs}))
        return
    check_sources()
    JOBS.extend([proof for _, proof in FAULTS] + proofs)
    for subject in {job[1] for job in JOBS}:
        with open(f'{directory}/{subject}.wat', encoding='latin-1') as text, open(f'{directory}/{subject}.map') as map:
            MODULES[subject] = Module(text.read(), map.read())
    before = Proven(os.environ.get('PROVEN'), directory)
    failed, runs, ways, totals, todo = False, [], set(), {}, []
    for number, (name, subject, *_) in enumerate(JOBS[len(FAULTS):], len(FAULTS)):
        if found := before.get(name, subject):
            ways |= found[1]
        else:
            todo.append(number)
    if len(todo) < len(proofs):
        print(f'{len(proofs) - len(todo)} cases are proven already for the same code and formulas.', flush=True)
    # Start with the slowest ones, so that no CPU has to wait for them at the end.
    todo.sort(key=lambda number: -before.seconds(JOBS[number][0]))
    counts = collections.Counter(JOBS[number][2].__name__ for number in todo)
    fork = multiprocessing.get_context('fork')
    global HARD
    HARD = fork.Manager().dict()
    with fork.Pool(len(os.sched_getaffinity(0))) as pool:
        if not before.get(before.FAULTS, 'FAULTS'):
            check_faults(pool)
            before.add(before.FAULTS, 'FAULTS', 0)
        for number, fine, answer, found, more in pool.imap_unordered(check, todo, 1):
            title, subject, f, _ = JOBS[number]
            name = f.__name__
            total = totals.setdefault(name, [0, 0, 0])
            totals[name] = total = [a + b for a, b in zip(total, (1, *(answer if fine else (0, 0))))]
            if fine:
                before.add(title, subject, answer[1], answer, more)
            else:
                print(answer, flush=True)
                failed = True
            if total[0] == counts[name]:
                print('{}: {} cases, {} results, {:.1f} s'.format(name, *total), flush=True)
            runs += found
            ways |= more
    before.write()
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(runs, file)
    if not names and not check_ways(ways):
        failed = True
    sys.exit(failed)


if __name__ == '__main__':
    main()
