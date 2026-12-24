#!/usr/bin/env python3
"""Prove with CBMC that functions keep their promises about memory.

  prove.py [NAME...]    all of them, or only these functions

Each function gets any arguments which it accepts according to its PROMISE in
the source. The proof covers every read and write, integer overflows, and that
its loops end. Calls count as if they did anything which their own promises
allow. So the promises are the only thing that the proofs share.

A promise that nothing can satisfy would make everything true. So the end of
each function also has to be within reach.
"""
import argparse, concurrent.futures, os, pathlib, re, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
NATIVE = HERE.parent.parent
BUILD = pathlib.Path(os.environ.get("BUILD_DIR", NATIVE.parent / "build/native")).resolve()

# File, function, and the functions whose promises stand for them. Other calls
# are part of the proof. Loops need LOOP, unless the number of passes is a
# constant that CBMC finds on its own, or one given here.
END = "the end is within reach"
PROOFS = [
    ("exif.c", "exif_orientation", []),
    ("bmp.c", "read_field", []),
    ("bmp.c", "read_table", []),
    ("bmp.c", "read_bitmap", ["read_field", "read_table"]),
    ("bmp.c", "read_row", []),
    ("bmp.c", "read_runs", []),
    ("bmp.c", "read_bitmap_pixels", ["read_row", "read_runs"]),
    ("png-chunks.c", "chunk_matches", []),
    ("png-chunks.c", "png_orientation", ["chunk_matches", "exif_orientation"]),
    ("apng.c", "next_chunk", ["chunk_matches"]),
    ("apng.c", "read_control", []),
    ("apng.c", "read_start", ["next_chunk", "read_control"]),
    ("apng.c", "data_size", ["next_chunk"]),
    ("apng.c", "put", []),
    ("apng.c", "end_chunk", ["put"]),
    ("apng.c", "put_data", ["put"]),
    ("apng.c", "still_file", ["put", "end_chunk", "put_data"]),
    ("apng.c", "draw_frame", []),
    ("apng.c", "remove_last", []),
    ("apng.c", "save", []),
    ("apng.c", "read_frame", ["next_chunk"]),
    ("apng.c", "read_end", ["next_chunk"]),
    ("apng.c", "apng_open", ["read_start", "png_orientation"]),
    ("apng.c", "apng_next", ["read_frame", "data_size", "still_file", "remove_last", "save", "draw_frame", "read_end"]),
    ("svg/values.c", "skip_spaces", []),
    ("svg/values.c", "at_end", ["skip_spaces"]),
    ("svg/values.c", "skip_word", []),
    ("svg/values.c", "read_number", ["skip_spaces"]),
    ("svg/values.c", "read_item", ["skip_spaces", "read_number"]),
    ("svg/values.c", "read_flag", ["skip_spaces"]),
    ("svg/values.c", "hex_color", []),
    ("svg/values.c", "name_color", []),
    ("svg/values.c", "read_color", ["skip_spaces", "skip_word", "read_number", "hex_color", "name_color"]),
    ("svg/values.c", "turn", []),
    ("svg/values.c", "combine", []),
    ("svg/values.c", "read_transform", ["skip_spaces", "skip_word", "at_end", "read_item", "turn", "combine"]),
    ("svg/path.c", "start_arc", ["turn"]),
    ("svg/path.c", "continue_arc", []),
    ("svg/path.c", "read_point", ["read_item"]),
    ("svg/path.c", "path_step", ["skip_spaces", "read_item", "read_flag", "read_point", "start_arc", "continue_arc"]),
    ("svg/cover.c", "row_of", []),
    ("svg/cover.c", "add_part", []),
    ("svg/cover.c", "clip_part", ["add_part"]),
    ("svg/cover.c", "add_line", ["row_of", "add_part", "clip_part"]),
    ("svg/cover.c", "cover_begin", []),
    ("svg/cover.c", "cover_line", ["add_line"]),
    ("svg/cover.c", "cover_close", ["cover_line"]),
    ("svg/cover.c", "cover_move", ["cover_close"]),
    ("svg/cover.c", "cover_quad", ["cover_line"]),
    ("svg/cover.c", "cover_cubic", ["cover_line"]),
    ("svg/stamp.c", "skip_name", ["skip_word"]),
    ("svg/stamp.c", "read_element", ["skip_name", "skip_spaces"]),
    ("svg/stamp.c", "is", ["skip_word"]),
    ("svg/stamp.c", "number", ["read_number", "at_end"]),
    ("svg/stamp.c", "read_opacity", ["number"]),
    ("svg/stamp.c", "read_paint", ["is", "read_color", "at_end", "read_opacity", "read_transform", "combine"]),
    ("svg/stamp.c", "draw_box", ["cover_line", "cover_move", "cover_cubic"]),
    ("svg/stamp.c", "draw_path", ["path_step", "cover_move", "cover_line", "cover_quad", "cover_cubic", "cover_close"]),
    ("svg/stamp.c", "draw_shape", ["number", "draw_box", "draw_path"]),
    ("svg/stamp.c", "fill_row", []),
    ("svg/stamp.c", "fill", ["fill_row"]),
    ("svg/stamp.c", "draw_element", ["read_opacity", "draw_shape", "cover_close", "fill", "cover_begin"]),
    ("svg/stamp.c", "draw", ["at_end", "skip_word", "skip_spaces", "read_element", "read_paint", "is", "draw_element"]),
    ("svg/stamp.c", "make_straight", []),
    ("svg/stamp.c", "draw_stamp", ["cover_begin", "draw", "make_straight"]),
]

def check_list():
    """Every promise that a proof relies on needs a proof too."""
    proven = {p[1] for p in PROOFS}
    missing = {name for p in PROOFS for name in p[2]} - proven
    if missing:
        raise SystemExit(f"Promises without a proof: {', '.join(sorted(missing))}")
    if len(proven) < len(PROOFS):
        raise SystemExit("Two functions in the list have the same name.")

def prototype(source, name):
    """The types and names of the parameters"""
    match = re.search(r"^(?:[\w *]+ \*?)?" + name + r"\((void|\w+ [^)]*)\)", source, re.M)
    if not match:
        raise SystemExit(f"{name} not found")
    parameters = [" ".join(p.split()) for p in match[1].split(",")]
    return [p for p in parameters if p != "void"]

def harness(file, name):
    files = [NATIVE / file, (NATIVE / file).with_suffix(".h")]
    source = "".join(f.read_text() for f in files if f.exists())
    declared, given = [], []
    for p in prototype(source, name):
        kind, variable, array = re.fullmatch(r"(.*?)(\w+)((?:\[[^\]]*\])*)", p).groups()
        if array:
            kind += "*"
        declared.append(f"\t{kind.replace('const', '')} {variable};\n")
        given.append(variable)
    return f'#include "{NATIVE / file}"\nvoid harness(void)\n{{\n{"".join(declared)}\t{name}({", ".join(given)});\n\t__CPROVER_assert(0, "{END}");\n}}\n'

def prove(job, options):
    file, name, promised, *unwind = job
    unwind = [x for u in unwind for x in ("--unwindset", u)]
    start = time.time()
    folder = pathlib.Path(tempfile.mkdtemp(prefix=name + "."))
    try:
        (folder / "harness.c").write_text(harness(file, name))
        def run(*command):
            try:
                r = subprocess.run(["prlimit", f"--as={options.memory << 30}"] + [str(c) for c in command], cwd=folder, capture_output=True, text=True, timeout=options.limit)
            except subprocess.TimeoutExpired:
                return 1, "rror: it takes too long"
            return r.returncode, r.stdout + r.stderr
        code, text = run("goto-cc", "-DCBMC", "-DNDEBUG", "-std=gnu11", "-I", HERE, "-I", NATIVE, "-I", BUILD / "prefix/include", "--function", "harness", "harness.c", HERE / "library.c", "-o", "a.goto")
        if code:
            return name, False, text[-3000:], time.time() - start
        replace = [x for p in promised for x in ("--replace-call-with-contract", p)]
        code, text = run("goto-instrument", "--dfcc", "harness", "--enforce-contract", name, *replace, "--apply-loop-contracts", "a.goto", "b.goto")
        if code:
            return name, False, text[-3000:], time.time() - start
        code, text = run("cbmc", "--bounds-check", "--pointer-check", "--pointer-overflow-check", "--signed-overflow-check", "--div-by-zero-check",
            "--undefined-shift-check", "--pointer-primitive-check", "--unwinding-assertions", *unwind,
            "--slice-formula", "--object-bits", "10", "--sat-solver", "cadical", "b.goto")
        failures = [l for l in text.splitlines() if l.endswith(": FAILURE")]
        count = re.search(r"\*\* 1 of (\d+) failed", text)
        good = code == 10 and count and len(failures) == 1 and END in failures[0]
        if good:
            text = f"{int(count[1]) - 1} checks"
        else:
            lines = [l for l in text.splitlines() if (l in failures and END not in l) or "rror" in l]
            text = "\n".join(lines[:30]) or (text[-2000:] if failures else "nothing reaches the end")
        return name, good, text, time.time() - start
    finally:
        if options.keep:
            print(folder)
        else:
            shutil.rmtree(folder)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("names", nargs="*")
    parser.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    parser.add_argument("--keep", action="store_true")
    parser.add_argument("--limit", type=int, default=3600, help="seconds for each function")
    parser.add_argument("--memory", type=int, default=6, help="GB for each function")
    options = parser.parse_args()
    check_list()
    jobs = [p for p in PROOFS if not options.names or p[1] in options.names]
    missing = set(options.names) - {p[1] for p in PROOFS}
    if missing:
        raise SystemExit(f"No proof for {', '.join(sorted(missing))}")
    failed = 0
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for done in concurrent.futures.as_completed([pool.submit(prove, j, options) for j in jobs]):
            name, good, text, seconds = done.result()
            print(f"{'proven' if good else 'FAILED'} {name}: {text if good else chr(10) + text} ({seconds:.0f} s)", flush=True)
            failed += not good
    sys.exit(failed > 0)

main()
