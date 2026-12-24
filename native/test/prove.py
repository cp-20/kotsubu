"""Prove for all samples that functions of the package compute what
formulas.py says.

    prove.py DIRECTORY [NAME...]

The directory has the subjects of kernels.c as text, from wasm-dis, and maps of
their static variables, from the linker. A proof is about the compiled code, for
the sizes used here. It shows that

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

twins.py uses this file, too, to compare assembly with C code.
"""
import json
import multiprocessing
import os
import random
import sys
import time
import z3
import formulas
from faults import FAULTS, UNSEEN
from formulas import NEVER, PROOFS
from instructions import KNOWN
from symbolic import BOUNDS, SPANS, Machine, Module, constant, join, most, run, span, term

LIMIT = 100_000_000  # steps of z3 for each question: a minute or so, 6 times what the hardest one needs
SHORT_LIMIT = 3_000_000  # when the answer should be easy

CALCULATIONS = {z3.Z3_OP_BADD, z3.Z3_OP_BSUB, z3.Z3_OP_BMUL, z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR}
NORMAL, VARIABLES = {}, {}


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


def numbers(terms, values):
    """What terms are for these values of variables"""
    result = []
    for start in range(0, len(terms), 100):
        some = terms[start:start + 100]
        whole = z3.Concat(*some, z3.BitVecVal(0, 8))
        number, size = constant(z3.simplify(z3.substitute(whole, *values))), whole.size()
        for x in some:
            size -= x.size()
            result.append(number >> size & (1 << x.size()) - 1)
    return result


# ---- Questions for the solver ----

def different(a, b):
    """The condition that two terms differ. What is calculated in both of them
    can be any number in its range: this is more than necessary, but simple."""
    found = [{x.get_id(): normal_id(x) for x in parts_of(term) if x.decl().kind() in CALCULATIONS} for term in (a, b)]
    common, variables, ranges, results = {*found[0].values()} & {*found[1].values()}, {}, [], []
    for term, ids in zip((a, b), found):
        replaced = []
        for x in parts_of(term, lambda part: ids.get(part.get_id()) not in common):
            if ids.get(x.get_id()) in common:
                variable = variables.setdefault(ids[x.get_id()], z3.FreshConst(x.sort()))
                low, high = span(x)
                ranges += [variable >= low, variable <= high, z3.ULE(variable, most(x))]
                replaced.append((x, variable))
        results.append(z3.substitute(term, *replaced))
    return z3.And(*ranges, results[0] != results[1])


def renamed(goal):
    """The goal with numbered variables, so that similar ones become equal"""
    return z3.substitute(goal, *((x, z3.BitVec(f'x{i}', x.size())) for i, x in enumerate(variables_of(goal).values())))


def impossible(goal, limit):
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', limit)
    solver.add(goal)
    return solver.check() == z3.unsat


def proven(statement, known, limit=LIMIT):
    """Whether a result is what its formula says. known: the goals that have
    been proven before. This gets the new one."""
    path, result, formula, before = statement
    # Prove more than necessary first: for any value of earlier results.
    some = [z3.substitute(x, *before) for x in (result, formula)]
    for condition in (different(*some), some[0] != some[1], result != formula):
        goal = renamed(normal(z3.And(path, condition)))
        if goal in known or impossible(goal, limit):
            known.add(goal)
            return True
    return False


def example_against(statement):
    """Inputs for which the formula is wrong"""
    path, result, formula, _ = statement
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', LIMIT)
    solver.add(path, result != formula)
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


def inputs_for(path, variables, i):
    """Values which lead this way through the function. The first ones are
    special numbers. Returns None if it's impossible to get here."""
    for _ in range(100):
        values = [(x, z3.BitVecVal(random.choice((0, 1, (1 << x.size() - 1) - 1, 1 << x.size() - 1, -1)) if i < 2 else
                                   random.getrandbits(x.size()), x.size())) for x in variables]
        if z3.is_true(z3.simplify(z3.substitute(path, *values))):
            return values
    solver = z3.Solver()
    solver.set('rlimit', LIMIT)
    solver.add(path)
    answer = solver.check()
    if answer == z3.unknown:
        raise Refused('nobody knows whether this way is possible')
    return [(x, solver.model().eval(x, model_completion=True)) for x in variables] if answer == z3.sat else None


def rehearse(machine, count=4):
    """Some values for the inputs of a run, with what is in memory after it"""
    machine.rehearsals = []
    addresses = sorted(machine.written.difference(machine.module.stack))
    results = [term(join([machine.memory[i]]), 8) for i in addresses]
    if machine.returned is not None:
        results.append(term(machine.returned, 32))
    path = z3.And(*machine.path)
    inputs = [part[0] for part in map(machine.at_first, machine.given | machine.wanted) if isinstance(part, tuple)]
    variables = variables_of(path, *inputs, *results).values()
    for i in range(count):
        values = inputs_for(path, variables, i)
        if values is None:
            return
        after = numbers(results, values)
        machine.rehearsals.append((values, dict(zip(addresses, after)), after[-1] if machine.returned is not None else None))


def recorded(machine, subject):
    """The same for replay.mjs"""
    name, arguments, _ = machine.start
    stack = machine.module.stack
    addresses = sorted((machine.given | machine.wanted).difference(machine.module.constants, stack))
    before = [term(join([machine.at_first(i)]), 8) for i in addresses]
    for values, after, returned in machine.rehearsals:
        yield {'subject': subject, 'name': name, 'arguments': arguments, 'stack': [stack.start, stack.stop],
               'before': [*zip(addresses, numbers(before, values))], 'after': [*after.items()], 'returned': returned}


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
    strange = machine.wanted.difference(machine.given, machine.margins, module.constants, module.stack)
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
        if any(name in self.results and name not in self.covered for name in variables_of(formula)):
            raise Refused('a formula has a result which nothing has proven before')
        variables = variables_of(result)
        for values, after, returned in self.machine.rehearsals:
            inputs = [(x, value) for x, value in values if x.decl().name() in variables]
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

    def execute(_):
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
    """Pairs of results and formulas. A condition has to be true."""
    for x in results:
        yield (x, z3.BoolVal(True)) if z3.is_bool(x) else x


def check_doubt(statement, machine):
    """The solver has to refuse a formula which is wrong for one input only."""
    path, result, formula, before = statement
    variables = variables_of(path, result, formula)
    here = z3.And(*(x == value for x, value in random.choice(machine.rehearsals)[0] if x.decl().name() in variables))
    wrong = z3.And(formula, z3.Not(here)) if z3.is_bool(formula) else z3.If(here, formula ^ 1, formula)
    if proven((path, result, wrong, before), set(), SHORT_LIMIT):
        raise Refused('the solver accepts a wrong formula, too')


def prove(module, f, case):
    """Returns the statements, and the machines after all runs."""
    groups, unfinished, known, proof = [], set(), set(), []

    def execute(prepare):
        group = []
        groups.append(group)
        unfinished.add(id(group))
        for machine in run(module, f.__name__, prepare, Recorder):
            machine.before = []
            check_reads(machine)
            rehearse(machine)
            group.append(machine)
            yield machine
        unfinished.remove(id(group))

    for result, formula in statements(f(execute, *case)):
        machine = groups[-1][-1] if groups else None
        statement = z3.And(*machine.path) if machine else z3.BoolVal(True), result, formula, [*machine.before] if machine else []
        if not proven(statement, known):
            raise Refused(f'result {len(proof)} is wrong for {example_against(statement)}')
        for values, _, _ in machine.rehearsals if machine else ():
            if not z3.is_true(z3.simplify(z3.substitute(result == formula, *values))):
                raise Refused(f'result {len(proof)} is not what the solver says')
        if machine and result.num_args():
            machine.before.append((result, z3.FreshConst(result.sort())))
        proof.append((statement, machine))
    if unfinished:
        raise Refused('there are more ways than those that it looks at')
    if not groups or not all(any(machine.rehearsals for machine in group) for group in groups):
        raise Refused('nothing was executed')
    checked = [x for x in proof if x[1] and x[1].rehearsals]
    if checked:
        check_doubt(*random.choice(checked))
    return proof, groups


# ---- Everything ----

JOBS, MODULES = [], {}


def branches(module):
    """All instructions that decide where to go: their function, a number, the
    ways that they have, and what they depend on"""
    found = {}
    for function, body in module.functions.items():
        todo = [(body, 0)]
        while todo:
            items, i = todo.pop()
            if i == len(items):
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
            if not is_size(condition, after):
                found[id(item)] = function, len(found), ways, condition
    return found


def is_size(condition, after):
    """Whether this only skips copying or filling zero bytes"""
    if condition[0] == 'i32.eqz':
        condition = condition[1]
    return condition[0] in ('local.tee', 'local.get') and len(after) > 0 and \
        after[0][0] in ('memory.copy', 'memory.fill') and after[0][-1] == ['local.get', condition[1]]


def text_of(item):
    return item if isinstance(item, str) else f'({" ".join(map(text_of, item))})'


def check(number):
    """One proof: whether it's right, a line about it or numbers, the runs for
    replay.mjs, and the functions and the ways that it has seen"""
    name, subject, f, case = JOBS[number]
    random.seed(name)
    for cache in (NORMAL, VARIABLES, BOUNDS, SPANS):
        cache.clear()
    module, start = MODULES[subject], time.process_time()
    try:
        proof, groups = prove(module, f, case)
        machines = [machine for group in groups for machine in group]
        runs = [x for machine in machines for x in recorded(machine, subject)]
        check_writes(f, case, groups)
    except (Refused, ValueError) as reason:
        return number, False, f'{name}: {reason}'[:2000], [], set(), set()
    places = branches(module)
    ways = {(subject, *places[item][:2], way) for machine in machines for item, way in machine.ways if item in places}
    return number, True, (len(proof), time.process_time() - start), runs, {(subject, x) for machine in machines for x in machine.called}, ways


def unseen(called, ways):
    """The ways which no proof goes, in functions that some proof calls"""
    for subject in sorted({subject for subject, _ in called}):
        for function, place, possible, condition in branches(MODULES[subject]).values():
            for way in possible:
                if (subject, function) in called and (subject, function, place, way) not in ways:
                    yield function[1:], way, text_of(condition)


def check_faults(pool):
    """Everything in faults.py has to have the right answer."""
    called, ways = set(), set()
    for number, fine, answer, _, functions, more in pool.imap(check, range(len(FAULTS)), 1):
        reason, job = FAULTS[number]
        if fine != (reason is None) or not fine and reason not in answer:
            sys.exit(f'faults.py says about {job[0]} "{reason or "this is right"}", but the answer was {answer}')
        called |= functions
        ways |= more
    if not UNSEEN <= {name for name, _, _ in unseen(called, ways)}:
        sys.exit(f'{UNSEEN} in faults.py has a way that no proof goes, and nobody has noticed it')
    print(f'{sum(reason is not None for reason, _ in FAULTS)} wrong functions and formulas are refused.', flush=True)


def main():
    directory, *names = sys.argv[1:]
    proofs = [proof for proof in PROOFS if not names or proof[0] in names or proof[2].__name__ in names]
    if not proofs:
        sys.exit('There is no such proof.')
    JOBS.extend([proof for _, proof in FAULTS] + proofs)
    for subject in {job[1] for job in JOBS}:
        with open(f'{directory}/{subject}.wat', encoding='latin-1') as text, open(f'{directory}/{subject}.map') as map:
            MODULES[subject] = Module(text.read(), map.read())
    failed, runs, called, ways, totals = False, [], set(), set(), {}
    with multiprocessing.get_context('fork').Pool(len(os.sched_getaffinity(0))) as pool:
        check_faults(pool)
        for number, fine, answer, found, functions, more in pool.imap_unordered(check, range(len(FAULTS), len(JOBS)), 1):
            name = JOBS[number][2].__name__
            total = totals.setdefault(name, [0, 0, 0])
            totals[name] = total = [a + b for a, b in zip(total, (1, *(answer if fine else (0, 0))))]
            if not fine:
                print(answer, flush=True)
                failed = True
            if total[0] == sum(proof[2].__name__ == name for proof in proofs):
                print('{}: {} cases, {} results, {:.1f} s'.format(name, *total), flush=True)
            runs += found
            called |= functions
            ways |= more
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(runs, file)
    for function, way, condition in unseen(called, ways) if not names else ():
        if not any(function == name and part in condition for name, part, _ in NEVER):
            print(f'{function}: no proof goes where this is {way}: {condition}'[:300])
            failed = True
    sys.exit(failed)


if __name__ == '__main__':
    main()
