"""Prove for all samples that functions of the package compute what
formulas.py says.

    prove.py DIRECTORY [NAME...]

The directory has the subjects of kernels.c as text, from wasm-dis. A proof is
about the compiled code, for the sizes used here. Sizes only decide how often
the same steps are repeated.

Such a proof relies on symbolic.py. So this also puts numbers into the formulas
that it has found for the memory after a run, and writes them to runs.json.
replay.mjs then checks that a real engine gets the same from these numbers.
terms.py checks how symbolic.py rewrites formulas.
"""
import json
import multiprocessing
import os
import random
import sys
import time
import z3
from formulas import IN, PROOFS
from symbolic import Machine, constant, join, most, parse, run, span, term

LIMIT = 100_000_000  # steps of z3 for each question: a minute or so, 6 times what the hardest one needs

CALCULATIONS = {z3.Z3_OP_BADD, z3.Z3_OP_BSUB, z3.Z3_OP_BMUL, z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR}
NORMAL = {}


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
    variables = [x for x in parts_of(goal) if z3.is_const(x) and x.decl().kind() == z3.Z3_OP_UNINTERPRETED]
    return z3.substitute(goal, *((x, z3.BitVec(f'x{i}', x.size())) for i, x in enumerate(variables)))


def impossible(goal):
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', LIMIT)
    solver.add(goal)
    answer = solver.check()
    return answer == z3.unsat, solver.model() if answer == z3.sat else 'a case that z3 did not find'


class Recorder(Machine):
    """A run that remembers how it has started"""

    def call(self, name, *arguments):
        if self.local is None:
            self.start = name[1:], arguments, dict(self.memory)
        return super().call(name, *arguments)


def variables_of(terms):
    return {x.decl().name(): x for whole in terms for x in parts_of(whole)
            if z3.is_const(x) and x.decl().kind() == z3.Z3_OP_UNINTERPRETED}


def numbers(terms, values):
    """What terms are for these values of variables"""
    whole = z3.Concat(*terms, z3.BitVecVal(0, 8))
    number = constant(z3.simplify(z3.substitute(whole, *values)))
    size, result = whole.size(), []
    for x in terms:
        size -= x.size()
        result.append(number >> size & (1 << x.size()) - 1)
    return result


def rehearse(machine, subject):
    """Some numbers for the unknown samples of a run, and what is in memory
    before and after it for these"""
    name, arguments, before = machine.start
    memory = [{address: term(join([part]), 8) for address, part in x.items() if address >= IN} for x in (before, machine.memory)]
    path = z3.And(*machine.path)
    variables = variables_of([*memory[0].values(), *memory[1].values(), path])
    for i in range(4):
        for _ in range(100):
            values = [(x, z3.BitVecVal(random.choice((0, 1, (1 << x.size() - 1) - 1, 1 << x.size() - 1, -1)) if i < 2 else
                                       random.getrandbits(x.size()), x.size())) for x in variables.values()]
            if z3.is_true(z3.simplify(z3.substitute(path, *values))):
                break
        else:
            solver = z3.Solver()
            solver.add(path)
            if solver.check() != z3.sat:
                return
            values = [(x, solver.model().eval(x, model_completion=True)) for x in variables.values()]
        # What a run reads without a value from here is unknown, too.
        named = {f'memory {address}': address for address in memory[1]}
        found = [[named[x.decl().name()], constant(value)] for x, value in values if x.decl().name() in named]
        yield values, {'subject': subject, 'name': name, 'arguments': arguments,
                       'before': found + [[*x] for x in zip(memory[0], numbers(memory[0].values(), values))],
                       'after': [[*x] for x in zip(memory[1], numbers(memory[1].values(), values))]}


def executed(text, proof):
    """The machines after the runs of a proof so far, and its results"""
    _, _, f, case = proof
    module, machines = parse(text), []

    def execute(prepare):
        for machine in run(module, f.__name__, prepare, Recorder):
            machines.append(machine)
            yield machine

    return machines, ((x, z3.BoolVal(True)) if z3.is_bool(x) else x for x in f(execute, *case))


def check(job):
    text, proof = job
    random.seed(proof[0])
    start, count, before, proven, runs, seen, samples = time.time(), 0, [], set(), [], 0, []
    machines, results = executed(text, proof)
    for result, formula in results:
        if len(machines) > seen:
            seen, rehearsals = len(machines), [*rehearse(machines[-1], proof[1])]
            samples = [values for values, _ in rehearsals]
            runs += [x for _, x in rehearsals]
        path = z3.And(*(machines[-1].path if machines else ()))
        # Prove more than necessary first: for any value of earlier results.
        some = [z3.substitute(x, *before) for x in (result, formula)]
        for condition in (different(*some), some[0] != some[1], result != formula):
            goal = renamed(normal(z3.And(path, condition)))
            done, example = (True, None) if goal in proven else impossible(goal)
            if done:
                break
        else:
            return f'{proof[0]}: result {count} is wrong for {example}'[:2000], False, []
        if any(not z3.is_true(z3.simplify(z3.substitute(result == formula, *values))) for values in samples):
            return f'{proof[0]}: result {count} is not what the solver says', False, []
        proven.add(goal)
        if result.num_args():
            before.append((result, z3.FreshConst(result.sort())))
        count += 1
    return f'{proof[0]}: {count} results, {time.time() - start:.1f} s', count > 0 and bool(runs), runs


def main():
    directory, *names = sys.argv[1:]
    proofs = [proof for proof in PROOFS if not names or proof[0] in names or proof[2].__name__ in names]
    texts = {}
    for _, subject, _, _ in proofs:
        with open(f'{directory}/{subject}.wat', encoding='latin-1') as file:
            texts[subject] = file.read()
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        failed, runs = not proofs, []
        for line, fine, found in pool.imap_unordered(check, [(texts[proof[1]], proof) for proof in proofs], 1):
            print(line, flush=True)
            failed |= not fine
            runs += found
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(runs, file)
    sys.exit(failed)


if __name__ == '__main__':
    main()
