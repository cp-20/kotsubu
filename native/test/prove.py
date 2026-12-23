"""Prove for all samples that functions of the package compute what
formulas.py says.

    prove.py DIRECTORY [NAME...]

The directory has the subjects of kernels.c as text, from wasm-dis. A proof is
about the compiled code, for the sizes used here. Sizes only decide how often
the same steps are repeated.

Such a proof relies on symbolic.py. This also executes each function there
with random samples and writes inputs and results to runs.json. replay.mjs
then checks that a real engine gets the same.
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


def executed(text, proof, kind=Machine):
    """The machines after the runs of a proof so far, and its results"""
    _, _, f, case = proof
    module, machines = parse(text), []

    def execute(prepare):
        for machine in run(module, f.__name__, prepare, kind):
            machines.append(machine)
            yield machine

    return machines, ((x, z3.BoolVal(True)) if z3.is_bool(x) else x for x in f(execute, *case))


def check(job):
    text, proof = job
    start, count, before, proven = time.time(), 0, [], set()
    machines, results = executed(text, proof)
    for result, formula in results:
        path = z3.And(*(machines[-1].path if machines else ()))
        # Prove more than necessary first: for any value of earlier results.
        some = [z3.substitute(x, *before) for x in (result, formula)]
        for condition in (different(*some), some[0] != some[1], result != formula):
            goal = renamed(normal(z3.And(path, condition)))
            done, example = (True, None) if goal in proven else impossible(goal)
            if done:
                break
        else:
            return f'{proof[0]}: result {count} is wrong for {example}'[:2000], False
        proven.add(goal)
        if result.num_args():
            before.append((result, z3.FreshConst(result.sort())))
        count += 1
    return f'{proof[0]}: {count} results, {time.time() - start:.1f} s', count > 0


class Rehearsal(Machine):
    """A run with random samples in a new memory, for replay.mjs"""
    runs = []

    def unknown(self, name, bits):
        most = (1 << bits) - 1
        extreme = 0, 1, most >> 1, (most >> 1) + 1, most
        return z3.BitVecVal(random.choice(extreme) if self.extreme else random.getrandbits(bits), bits)

    def untouched(self, address):
        return 0

    def data(self):
        values = {address: term(join([part]), 8) for address, part in self.memory.items() if address >= IN}
        return [[address, constant(z3.simplify(value))] for address, value in values.items()]

    def call(self, name, *arguments):
        if self.local:
            return super().call(name, *arguments)
        before = self.data()
        super().call(name, *arguments)
        self.runs.append({'subject': self.subject, 'name': name[1:], 'arguments': arguments, 'before': before, 'after': self.data()})


def rehearse(texts, proofs):
    random.seed(1)
    for proof in proofs:
        for i in range(4):
            Rehearsal.subject, Rehearsal.extreme = proof[1], i < 2
            machines, results = executed(texts[proof[1]], proof, Rehearsal)
            while not machines:
                next(results)
    return Rehearsal.runs


def main():
    directory, *names = sys.argv[1:]
    proofs = [proof for proof in PROOFS if not names or proof[0] in names or proof[2].__name__ in names]
    texts = {}
    for _, subject, _, _ in proofs:
        with open(f'{directory}/{subject}.wat', encoding='latin-1') as file:
            texts[subject] = file.read()
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(rehearse(texts, proofs), file)
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        failed = not proofs
        for line, fine in pool.imap_unordered(check, [(texts[proof[1]], proof) for proof in proofs], 1):
            print(line, flush=True)
            failed |= not fine
    sys.exit(failed)


if __name__ == '__main__':
    main()
