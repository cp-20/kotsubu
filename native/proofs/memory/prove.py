#!/usr/bin/env python3
"""Prove with CBMC that functions keep their promises about memory.

  prove.py [NAME...]          all functions with a PROMISE, or only these. Several files can
                              have one with the same name.
  prove.py --file FILE...     those of these files, e.g. svg/path.c
  prove.py --missing          functions that no proof reaches yet
  prove.py --trace PROPERTY NAME
                              how it can fail, e.g. --trace read_row.pointer_dereference.3 read_row

Each function gets any arguments which it accepts according to its PROMISE in
the source, and static variables have any value. The proof covers every read
and write of the code, integer overflows, and that its loops end. Calls of
functions with a PROMISE count as if they did anything which that allows.
Functions without one are part of the proofs of their callers. So the promises
are the only thing that the proofs share.

A promise that nothing can satisfy would make everything true. So the end of
each function also has to be within reach. faults.c has faults that have to be
found first.

Loops need LOOP. CBMC unwinds loops with a constant number of passes by itself,
but only if no other loop in the same proof has LOOP. The option "unwind" is for
the other ones.
A comment right before a function, or before its PROMISE in a header, can have
further options: "Proof: inline f g; unwind f.0:9; object-bits 12; values".
"inline" takes the code of f instead of its promise. Calculations with vectors
give any result, except with "values", and loads do so with "any-loads" (see
wasm_simd128.h). "products" is for small facts about products (see lines.h),
which z3 proves. This program is part of the Python package z3-solver. "choose"
is for functions that look something up in a large table (see contracts.h).
"cases X" proves the function twice, with the macro X as 1 and as 0. That is
much faster if promises tell two kinds of data apart. X stands for a condition
that doesn't change during the function, and both parts of these promises have
to say themselves which kind they are for.
"conversions" also proves that numbers fit where the function converts them to
integers. In svg/, only functions with this option may convert numbers with a
fractional part.
"trusted" takes the promise without a proof. It is for tiny functions with a
fact that CBMC can't express, such as that all pointers in a list are valid, and
as long as nobody has proven a promise that others need. --missing names them,
and it also lists what only they contain.
"""
import argparse, collections, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
NATIVE = HERE.parent.parent
BUILD = pathlib.Path(os.environ.get("BUILD_DIR", NATIVE.parent / "build/native")).resolve()
WORK = BUILD / "memory"
END = "the end is within reach"
COMPILE = ["goto-cc", "-DCBMC", "-DNDEBUG", "-DHAVE_CONFIG_H", "-std=gnu11", "-include", HERE / "wasm32.h"] + [x for folder in
    (HERE, NATIVE, BUILD / "prefix/include", BUILD / "avif/prefix/include", BUILD / "font", BUILD / "jpeg/src", BUILD / "jpeg/out", BUILD / "webp", BUILD / "webp/out") for x in ("-I", folder)]
# What has to be true about all code. goto-instrument adds this before the
# promises. What they read and calculate themselves isn't checked: if something
# isn't there, its value is unknown, so nobody can prove or learn anything from
# it. These checks would take most of the time.
CHECKS = ["--bounds-check", "--pointer-check", "--pointer-overflow-check", "--signed-overflow-check", "--div-by-zero-check", "--undefined-shift-check",
    "--pointer-primitive-check"]
SOLVE = ["--no-standard-checks", "--malloc-may-fail", "--malloc-fail-null", "--unwinding-assertions", "--no-self-loops-to-assumptions", "--slice-formula"]

# Options without a value, which the code can see as ANY_LOADS and so on
SWITCHES = "values", "any-loads", "products", "choose"

# What the proofs assume about libraries. A file with the name of the unit has
# no part in its own proofs.
LIBRARY = {p.stem: WORK / f"library-{p.stem}.goto" for p in sorted((HERE / "library").glob("*.c"))}

def run(command, folder=None, limit=None, memory=None):
    if memory:
        command = ["prlimit", f"--as={memory << 30}"] + command
    try:
        r = subprocess.run([str(c) for c in command], cwd=folder, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return 1, "error: it takes too long"
    return r.returncode, r.stdout + r.stderr

class Unit:
    """A C file with everything that it includes: its functions, and which of them call which"""
    def __init__(self, path):
        self.path = path
        self.functions, self.promises, self.about, self.calls, self.pointers, self.error = {}, {}, {}, {}, set(), None
        out = WORK / (re.sub(r"\W", "-", str(path.relative_to(NATIVE))) + ".goto")
        # The outline has everything except needs() and gives(). Only numbers from
        # anything() matter there.
        for outline in ["-DOUTLINE"], []:
            code, text = run([*COMPILE, *outline, "-c", path, "-o", out])
            if code:
                self.error = "\n".join([l for l in text.splitlines() if "error" in l][:5]) or text[-500:]
                return
            code, text = run(["cbmc", "--show-symbol-table", "--json-ui", out])
            table = next(x for x in json.loads(text) if "symbolTable" in x)["symbolTable"]
            if not any(name.startswith("anything_") for name in table):
                break
        for name, symbol in table.items():
            if symbol["type"].get("id") != "code" or symbol["isType"]:
                continue
            place = pathlib.Path(symbol["location"].get("file", "")), int(symbol["location"].get("line", 0))
            if name.startswith("contract::"):
                self.promises[name[10:]] = place
                # The numbers from anything() in gives()
                names = re.findall(r'"identifier": {"id": "(\w+)"}', json.dumps(symbol["type"]["namedSub"]["#spec_ensures"]))
                self.about[name[10:]] = {n for n in names if n in table and table[n]["isExtern"] and table[n]["type"]["id"] == "signedbv"}
                if any(kind.get("id") == "pointer" for kind in written(symbol["type"])):
                    self.pointers.add(name[10:])
            elif symbol["prettyValue"] and place[0].is_relative_to(NATIVE) and (path.parent == HERE or not place[0].is_relative_to(HERE)):
                # A parameter x of f which hides a variable has the name f$$x there.
                self.functions[name] = *place, symbol["prettyType"].replace(f"{name}$$", "")
        if path.parent.name == "svg":
            code, text = run(["cbmc", "--no-standard-checks", "--conversion-check", "--show-properties", out])
            for name in set(re.findall(r"function (\w+)\n.* on float to \w+ integer type conversion", text)) & self.functions.keys():
                if "conversions" not in options_of(self, name):
                    self.error = f"{name}() converts a number to an integer. Use limited() or limited_between(), or the option \"conversions\"."
        code, text = run(["goto-instrument", "--call-graph", out])
        for caller, callee in re.findall(r"^(\w+) -> (\w+)$", text, re.M):
            self.calls.setdefault(caller, set()).add(callee)

    def reached(self, name, inline=()):
        """The promises that a proof uses, and the functions that it contains"""
        used, inside, rest = set(), set(), [name]
        while rest:
            for callee in self.calls.get(rest.pop(), ()):
                if callee == name or callee in self.promises and callee not in inline:
                    used.add(callee)
                elif callee not in inside:
                    inside.add(callee)
                    rest.append(callee)
        return used, inside

def written(promise):
    """The types of what a promise writes"""
    for target in promise["namedSub"].get("#spec_assigns", {}).get("sub", []):
        target = target["sub"][1]
        for t in target["sub"][1]["sub"] if target["id"] == "conditional_target_group" else [target]:
            yield t["namedSub"]["type"]

def options_of(unit, name):
    """The comment with "Proof:" before a function or its promise"""
    found = {}
    for place in filter(None, (unit.functions[name], unit.promises.get(name))):
        lines = place[0].read_text().splitlines()[:place[1]]
        blank = max([i for i, l in enumerate(lines) if not l.strip()], default=0)
        match = re.search(r"Proof:(.*?)\*/", " ".join(l.strip().lstrip("*") for l in lines[blank:]))
        for option in match[1].split(";") if match else []:
            key, *values = option.split()
            known = found.setdefault(key, [])
            known += [v for v in values if v not in known]
    unknown = found.keys() - {"inline", "unwind", "object-bits", "trusted", "cases", "conversions", *SWITCHES}
    if unknown:
        raise SystemExit(f"{name}: unknown options for the proof: {', '.join(unknown)}")
    return found

def parameters(kind):
    """Split "int (const char *text, int n)" into types and names"""
    inner, parts, depth = kind[kind.index("(") + 1:kind.rindex(")")], [""], 0
    for c in inner:
        depth += c in "([{"
        depth -= c in ")]}"
        if c == "," and not depth:
            parts.append("")
        else:
            parts[-1] += c
    for p in parts:
        if p.strip() not in ("", "void"):
            p = re.sub(r"\bconst\b", "", p).strip()
            yield p, (re.search(r"\(\*\s*(\w+)\)", p) or re.search(r"(\w+)$", p))[1]

def prove(unit, name, options, title=None):
    """Whether a function keeps its promise, what is wrong or how much was checked, and the time"""
    title = title or name
    cases = [f"{x}={n}" for x in options_of(unit, name).get("cases", ()) for n in (1, 0)]
    if not cases:
        return title, *prove_case(unit, name, options, title)
    good, texts, seconds = zip(*(prove_case(unit, name, options, title, case) for case in cases))
    return title, all(good), "; ".join(f"{case}: {text}" for case, text in zip(cases, texts)), sum(seconds)

def prove_case(unit, name, options, title, case=""):
    start = time.time()
    extra = options_of(unit, name)
    given = list(parameters(unit.functions[name][2]))
    folder = WORK / (re.sub(r"\W", "-", title) + case)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "harness.c").write_text(f'#include "{unit.path}"\nvoid harness(void)\n{{\n' + "".join(f"\t{p};\n" for p, _ in given)
        + f'\t{name}({", ".join(n for _, n in given)});\n\t__CPROVER_assert(0, "{END}");\n}}\n')
    def failed(text):
        return False, text, time.time() - start
    if "choose" in extra and unit.about[name]:
        return failed(f"gives() can't say something about {' '.join(unit.about[name])}, which has only one value in this proof")
    code, text = run([*COMPILE, *(["-D" + case] if case else []), *("-D" + x.upper().replace("-", "_") for x in SWITCHES if x in extra), "--function", "harness", "harness.c", *(p for n, p in LIBRARY.items() if n != unit.path.stem), "-o", "a.goto"], folder)
    if code:
        return failed(text[-3000:])
    # goto-instrument would take loops without LOOP for faults. So they have to
    # be gone before it looks at the others.
    if "unwind" in extra:
        code, text = run(["goto-instrument", *(x for u in extra["unwind"] for x in ("--unwindset", u)), "--unwinding-assertions", "a.goto", "a.goto"], folder)
        if code:
            return failed(text[-3000:])
    used, _ = unit.reached(name, extra.get("inline", ()))
    enforce = "--enforce-contract-rec" if name in used else "--enforce-contract"
    callees = sorted(used - {name})
    if unit.pointers & used:
        # CBMC would take the same value after each call. That is a contradiction if they differ, and then everything is true.
        return failed(f"writes() needs pointer(p) for each pointer p: {', '.join(sorted(unit.pointers & used))}")
    # Only the promises of these functions count. Preparing their code too can
    # take minutes.
    for step in [x for p in callees for x in ("--remove-function-body", p)], ["--drop-unused-functions"], ["--add-library"], CHECKS + ["--conversion-check"] * ("conversions" in extra):
        code, text = run(["goto-instrument", *step, "a.goto", "a.goto"], folder)
        if code:
            return failed(text[-3000:])
    # The program itself knows whether any loop in it has LOOP, also one that
    # comes from a macro or from library/. That has lessens(), and maybe keeps().
    program = (folder / "a.goto").read_bytes()
    loops = ["--apply-loop-contracts"] if b"#spec_decreases" in program or b"#spec_loop_invariant" in program else []
    code, text = run(["goto-instrument", "--dfcc", "harness", enforce, name, *(x for p in callees for x in ("--replace-call-with-contract", p)),
        *loops, "a.goto", "b.goto"], folder, options.limit, options.memory)
    if code:
        return failed(text[-3000:])
    # stayed() needs __CPROVER_was_freed(). For the promise of a called
    # function, goto-instrument checks that the block is in frees(). But it
    # looks in the wrong list, which is always empty. So this check gets an
    # empty body.
    check = "__CPROVER_contracts_check_replace_ensures_was_freed_preconditions"
    for step in ["--remove-function-body", check], ["--generate-function-body", check, "--generate-function-body-options", "nondet-return"]:
        code, text = run(["goto-instrument", *step, "b.goto", "b.goto"], folder)
        if code:
            return failed(text[-3000:])
    # This is much faster for files with large tables, which use anything().
    tables = ["--arrays-uf-always"] if any(unit.about.values()) else []
    command = ["cbmc", *SOLVE, *tables, *(["--z3"] if "products" in extra else ["--sat-solver", "cadical"]), "b.goto"]
    def solve(*more):
        # Some tables of a proof have an entry for each possible object. Small ones make it several times faster, and CBMC tells if they aren't enough.
        for bits in extra.get("object-bits", ["8", "9", "10", "12"]):
            code, text = run([*command, "--object-bits", bits, *more], folder, options.limit, options.memory)
            if "too many addressed objects" not in text:
                break
        return code, text
    if options.trace:
        code, text = solve("--property", options.trace, "--trace", "--trace-show-function-calls")
        hidden = re.compile(r"__CPROVER_contracts|^$|^-+$|write_set|__car|^State.*library")
        return False, "\n".join([l for l in text.splitlines() if not hidden.search(l)][-options.lines:]), time.time() - start
    # The same program needs no second proof.
    key = hashlib.sha256((folder / "b.goto").read_bytes() + repr(command).encode()).hexdigest()
    done = folder / "proven"
    if done.exists() and done.read_text().startswith(key) and not options.again:
        return True, done.read_text().split("\n")[1] + ", as before", time.time() - start
    code, text = solve()
    failures = [l for l in text.splitlines() if l.endswith(": FAILURE")]
    count = re.search(r"\*\* 1 of (\d+) failed", text)
    if code == 10 and count and len(failures) == 1 and END in failures[0]:
        text = f"{int(count[1]) - 1} checks"
        done.write_text(f"{key}\n{text}")
        return True, text, time.time() - start
    lines = [l for l in text.splitlines() if l in failures and END not in l or "rror" in l]
    return failed("\n".join(lines[:options.lines]) or ("nothing reaches the end" if code == 0 else text[-2000:]))

def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--file", action="append", default=[])
    parser.add_argument("--missing", action="store_true")
    parser.add_argument("--trace")
    parser.add_argument("--again", action="store_true", help="also what is proven already")
    parser.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    parser.add_argument("--limit", type=int, default=1800, help="seconds for each function")
    parser.add_argument("--memory", type=int, default=6, help="GB for each function")
    parser.add_argument("--lines", type=int, default=30, help="of what is wrong")
    options = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    paths = [p for folder in (".", "svg", "vp8", "complete", "proofs/memory/patched") for p in sorted((NATIVE / folder).glob("*.c"))]
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for code, text in pool.map(lambda n: run([*COMPILE, "-c", HERE / f"library/{n}.c", "-o", LIBRARY[n]]), LIBRARY):
            if code:
                raise SystemExit(text)
        test, *units = pool.map(Unit, [HERE / "faults.c", *paths])
        jobs, inside = {}, set()
        for unit in units:
            for name in unit.promises.keys() & unit.functions.keys():
                if "trusted" not in options_of(unit, name):
                    inside |= {(unit.functions[f][:2]) for f in unit.reached(name)[1] & unit.functions.keys()}
                # A function of a header is proven once.
                place = unit.functions[name][:2]
                if (name, place) not in jobs or unit.path.stem == place[0].stem:
                    jobs[name, place] = unit
        # Several files can have a function with the same name.
        count = collections.Counter(name for name, _ in jobs)
        jobs = {name if count[name] == 1 else f"{name} ({place[0].relative_to(NATIVE)})": (unit, name, place) for (name, place), unit in jobs.items()}
        trusted = sorted(title for title, (unit, name, _) in jobs.items() if "trusted" in options_of(unit, name))
        if options.missing:
            seen, promised = set(), {place for *_, place in jobs.values()}
            for unit in units:
                names = [n for n, place in unit.functions.items() if place[:2] not in promised | inside | seen]
                seen |= {unit.functions[n][:2] for n in names}
                if unit.error or names:
                    print(f"{unit.path.relative_to(NATIVE)}: {unit.error or ' '.join(sorted(names))}")
            print(f"{len(jobs)} functions with a promise, {len(inside)} inside of them, {len(seen)} without a proof")
            print(f"{len(trusted)} promises are trusted: {' '.join(trusted)}")
            return
        wrong = [f"{u.path.relative_to(NATIVE)}: {u.error}" for u in units if u.error and u.promises]
        chosen = {title: job for title, job in jobs.items() if not (options.names or options.file) or job[1] in options.names
            or job[2][0].relative_to(NATIVE).as_posix() in options.file}
        if missing := set(options.names) - {name for _, name, _ in chosen.values()}:
            raise SystemExit(f"No promise for {', '.join(sorted(missing))}" + "".join(f"\n{u.path.relative_to(NATIVE)}: {u.error}" for u in units if u.error))
        chosen = {title: job for title, job in chosen.items() if title not in trusted}
        if not options.trace:
            faults = sorted(test.functions.keys() & test.promises.keys())
            if test.error or not faults:
                raise SystemExit(f"faults.c: {test.error or 'nothing is there'}")
            quick = argparse.Namespace(**{**vars(options), "limit": 30})
            for name, good, text, _ in pool.map(lambda n: prove(test, n, quick), faults):
                if good == name.startswith("bad_"):
                    raise SystemExit(f"The prover is wrong about {name} in faults.c: {text}")
        failed = 0
        for done in concurrent.futures.as_completed([pool.submit(prove, unit, name, options, title) for title, (unit, name, _) in chosen.items()]):
            name, good, text, seconds = done.result()
            print(f"{'proven' if good else 'FAILED'} {name}: {text if good else chr(10) + text} ({seconds:.0f} s)", flush=True)
            failed += not good
    print(f"{len(chosen) - failed} of {len(chosen)} functions proven")
    sys.exit(failed > 0)

main()
