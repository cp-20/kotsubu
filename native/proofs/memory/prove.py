#!/usr/bin/env python3
"""Prove with CBMC that functions keep their promises about memory.

  prove.py [NAME...]          all functions with a PROMISE, or only these
  prove.py --file FILE...     those of these files, e.g. svg/path.c
  prove.py --missing          functions that no proof reaches yet
  prove.py --trace PROPERTY NAME
                              how it can fail, e.g. --trace read_row.pointer_dereference.3 read_row

Each function gets any arguments which it accepts according to its PROMISE in
the source, and static variables have any value. The proof covers every read
and write, integer overflows, and that its loops end. Calls of functions with
a PROMISE count as if they did anything which that allows. Functions without
one are part of the proofs of their callers. So the promises are the only
thing that the proofs share.

A promise that nothing can satisfy would make everything true. So the end of
each function also has to be within reach. faults.c has faults that have to be
found first.

Loops need LOOP. CBMC unwinds loops with a constant number of passes by itself,
but only if no other loop in the same proof has LOOP. The option "unwind" is for
the other ones.
A comment right before a function, or before its PROMISE in a header, can have
further options: "Proof: inline f g; unwind f.0:9; object-bits 12; values".
"inline" takes the code of f instead of its promise. Calculations with vectors
give any result, except with "values" (see wasm_simd128.h). "trusted" takes the
promise without a proof. It is for tiny functions with a fact that CBMC can't
express, such as that all pointers in a list are valid. --missing names them.
"""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
NATIVE = HERE.parent.parent
BUILD = pathlib.Path(os.environ.get("BUILD_DIR", NATIVE.parent / "build/native")).resolve()
WORK = BUILD / "memory"
END = "the end is within reach"
COMPILE = ["goto-cc", "-DCBMC", "-DNDEBUG", "-DHAVE_CONFIG_H", "-std=gnu11", "-include", HERE / "wasm32.h"] + [x for folder in
    (HERE, NATIVE, BUILD / "prefix/include", BUILD / "avif/prefix/include", BUILD / "font", BUILD / "jpeg/src", BUILD / "jpeg/out", BUILD / "webp", BUILD / "webp/out") for x in ("-I", folder)]
CHECKS = ["--bounds-check", "--pointer-check", "--pointer-overflow-check", "--signed-overflow-check", "--div-by-zero-check", "--undefined-shift-check",
    "--pointer-primitive-check", "--unwinding-assertions", "--no-self-loops-to-assumptions", "--slice-formula", "--sat-solver", "cadical"]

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
        self.functions, self.promises, self.calls, self.pointers, self.error = {}, {}, {}, set(), None
        out = WORK / (re.sub(r"\W", "-", str(path.relative_to(NATIVE))) + ".goto")
        code, text = run([*COMPILE, "-c", path, "-o", out])
        if code:
            self.error = "\n".join([l for l in text.splitlines() if "error" in l][:5]) or text[-500:]
            return
        code, text = run(["cbmc", "--show-symbol-table", "--json-ui", out])
        table = next(x for x in json.loads(text) if "symbolTable" in x)["symbolTable"]
        for name, symbol in table.items():
            if symbol["type"].get("id") != "code" or symbol["isType"]:
                continue
            place = pathlib.Path(symbol["location"].get("file", "")), int(symbol["location"].get("line", 0))
            if name.startswith("contract::"):
                self.promises[name[10:]] = place
                if any(kind.get("id") == "pointer" for kind in written(symbol["type"])):
                    self.pointers.add(name[10:])
            elif symbol["prettyValue"] and place[0].is_relative_to(NATIVE) and (path.parent == HERE or not place[0].is_relative_to(HERE)):
                # A parameter x of f which hides a variable has the name f$$x there.
                self.functions[name] = *place, symbol["prettyType"].replace(f"{name}$$", "")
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
    for place in (unit.functions[name], unit.promises[name]):
        lines = place[0].read_text().splitlines()[:place[1]]
        blank = max([i for i, l in enumerate(lines) if not l.strip()], default=0)
        match = re.search(r"Proof:(.*?)\*/", " ".join(l.strip().lstrip("*") for l in lines[blank:]))
        for option in match[1].split(";") if match else []:
            key, *values = option.split()
            found.setdefault(key, []).extend(values)
    unknown = found.keys() - {"inline", "unwind", "object-bits", "values", "trusted"}
    if unknown:
        raise SystemExit(f"{name}: unknown options for the proof: {', '.join(unknown)}")
    return found

def loop_macros():
    """LOOP, and all macros that contain it"""
    macros = {}
    for p in NATIVE.rglob("*.[ch]"):
        for m in re.finditer(r"^#define (\w+)((?:.*\\\n)*.*)", p.read_text(), re.M):
            macros[m[1]] = macros.get(m[1], "") + m[2]
    found = {"LOOP"}
    while new := {name for name, code in macros.items() if name not in found and found & set(re.findall(r"\w+", code))}:
        found |= new
    return found

LOOPS = loop_macros()

def has_loops(function):
    """Whether any of its loops has LOOP"""
    lines = function[0].read_text().splitlines()[function[1] - 1:]
    end = lines.index("}") if "}" in lines else len(lines)
    return any(LOOPS & set(re.findall(r"\w+", l)) for l in lines[:end])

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

def prove(unit, name, options):
    start = time.time()
    extra = options_of(unit, name)
    given = list(parameters(unit.functions[name][2]))
    folder = WORK / name
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "harness.c").write_text(f'#include "{unit.path}"\nvoid harness(void)\n{{\n' + "".join(f"\t{p};\n" for p, _ in given)
        + f'\t{name}({", ".join(n for _, n in given)});\n\t__CPROVER_assert(0, "{END}");\n}}\n')
    def failed(text):
        return name, False, text, time.time() - start
    code, text = run([*COMPILE, *(["-DVALUES"] if "values" in extra else []), "--function", "harness", "harness.c", *(p for n, p in LIBRARY.items() if n != unit.path.stem), "-o", "a.goto"], folder)
    if code:
        return failed(text[-3000:])
    # goto-instrument would take loops without LOOP for faults. So they have to
    # be gone before it looks at the others.
    if "unwind" in extra:
        code, text = run(["goto-instrument", *(x for u in extra["unwind"] for x in ("--unwindset", u)), "--unwinding-assertions", "a.goto", "a.goto"], folder)
        if code:
            return failed(text[-3000:])
    used, inside = unit.reached(name, extra.get("inline", ()))
    enforce = "--enforce-contract-rec" if name in used else "--enforce-contract"
    callees = sorted(used - {name})
    if unit.pointers & used:
        # CBMC would take the same value after each call. That is a contradiction if they differ, and then everything is true.
        return failed(f"writes() needs pointer(p) for each pointer p: {', '.join(sorted(unit.pointers & used))}")
    # Only the promises of these functions count. Preparing their code too can
    # take minutes.
    for step in [x for p in callees for x in ("--remove-function-body", p)], ["--drop-unused-functions"]:
        code, text = run(["goto-instrument", *step, "a.goto", "a.goto"], folder)
        if code:
            return failed(text[-3000:])
    loops = ["--apply-loop-contracts"] if any(has_loops(unit.functions[f]) for f in inside & unit.functions.keys() | {name}) else []
    code, text = run(["goto-instrument", "--dfcc", "harness", enforce, name, *(x for p in callees for x in ("--replace-call-with-contract", p)),
        *loops, "a.goto", "b.goto"], folder, options.limit, options.memory)
    if code:
        return failed(text[-3000:])
    command = ["cbmc", *CHECKS, "--object-bits", extra.get("object-bits", ["10"])[-1], "b.goto"]
    if options.trace:
        code, text = run([*command, "--property", options.trace, "--trace", "--trace-show-function-calls"], folder, options.limit, options.memory)
        hidden = re.compile(r"__CPROVER_contracts|^$|^-+$|write_set|__car|^State.*library")
        return name, False, "\n".join([l for l in text.splitlines() if not hidden.search(l)][-options.lines:]), time.time() - start
    # The same program needs no second proof.
    key = hashlib.sha256((folder / "b.goto").read_bytes() + repr(command).encode()).hexdigest()
    done = folder / "proven"
    if done.exists() and done.read_text().startswith(key) and not options.again:
        return name, True, done.read_text().split("\n")[1] + ", as before", time.time() - start
    code, text = run(command, folder, options.limit, options.memory)
    failures = [l for l in text.splitlines() if l.endswith(": FAILURE")]
    count = re.search(r"\*\* 1 of (\d+) failed", text)
    if code == 10 and count and len(failures) == 1 and END in failures[0]:
        text = f"{int(count[1]) - 1} checks"
        done.write_text(f"{key}\n{text}")
        return name, True, text, time.time() - start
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
    paths = [p for folder in (".", "svg", "vp8", "complete") for p in sorted((NATIVE / folder).glob("*.c"))]
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for code, text in pool.map(lambda n: run([*COMPILE, "-c", HERE / f"library/{n}.c", "-o", LIBRARY[n]]), LIBRARY):
            if code:
                raise SystemExit(text)
        test, *units = pool.map(Unit, [HERE / "faults.c", *paths])
        jobs, inside = {}, set()
        for unit in units:
            for name in unit.promises.keys() & unit.functions.keys():
                inside |= {(unit.functions[f][:2]) for f in unit.reached(name)[1] & unit.functions.keys()}
                # A function of a header is proven once.
                if name not in jobs or unit.path.stem == unit.functions[name][0].stem:
                    if name in jobs and jobs[name].functions[name][:2] != unit.functions[name][:2]:
                        raise SystemExit(f"Two functions have the name {name}.")
                    jobs[name] = unit
        trusted = sorted(n for n, u in jobs.items() if "trusted" in options_of(u, n))
        if options.missing:
            seen = set()
            for unit in units:
                names = [n for n, place in unit.functions.items() if n not in jobs and place[:2] not in inside | seen]
                seen |= {unit.functions[n][:2] for n in names}
                if unit.error or names:
                    print(f"{unit.path.relative_to(NATIVE)}: {unit.error or ' '.join(sorted(names))}")
            print(f"{len(jobs)} functions with a promise, {len(inside)} inside of them, {len(seen)} without a proof")
            print(f"{len(trusted)} promises are trusted: {' '.join(trusted)}")
            return
        wrong = [f"{u.path.relative_to(NATIVE)}: {u.error}" for u in units if u.error and u.promises]
        chosen = {n: u for n, u in jobs.items() if not (options.names or options.file) or n in options.names
            or u.functions[n][0].relative_to(NATIVE).as_posix() in options.file}
        if missing := set(options.names) - chosen.keys():
            raise SystemExit(f"No promise for {', '.join(sorted(missing))}" + "".join(f"\n{u.path.relative_to(NATIVE)}: {u.error}" for u in units if u.error))
        chosen = {n: u for n, u in chosen.items() if n not in trusted}
        if not options.trace:
            faults = sorted(test.functions.keys() & test.promises.keys())
            if test.error or not faults:
                raise SystemExit(f"faults.c: {test.error or 'nothing is there'}")
            quick = argparse.Namespace(**{**vars(options), "limit": 30})
            for name, good, text, _ in pool.map(lambda n: prove(test, n, quick), faults):
                if good == name.startswith("bad_"):
                    raise SystemExit(f"The prover is wrong about {name} in faults.c: {text}")
        failed = 0
        for done in concurrent.futures.as_completed([pool.submit(prove, u, n, options) for n, u in chosen.items()]):
            name, good, text, seconds = done.result()
            print(f"{'proven' if good else 'FAILED'} {name}: {text if good else chr(10) + text} ({seconds:.0f} s)", flush=True)
            failed += not good
    print(f"{len(chosen) - failed} of {len(chosen)} functions proven")
    sys.exit(failed > 0)

main()
