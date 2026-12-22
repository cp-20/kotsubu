"""Specialize a private copy of libwebp. Leave all probability choices intact."""
from pathlib import Path
import re
import sys


def extract(code, start, end):
    if code.count(start) != 1:
        raise ValueError(f"expected a single {start}")
    first = code.index(start)
    return code[first:code.index(end, first)]


def specialize(code):
    def change(before, after, count=1):
        nonlocal code
        if code.count(before) != count:
            raise ValueError(f"unexpected count for {before}")
        code = code.replace(before, after)

    change("  int n = res->first;", "  LiveWord w = live_word(bw);\n  int n = res->first;")
    change("VP8PutBit(bw,", "live_bit(&w, bw,", 21)
    change("VP8PutBitUniform(bw, sign)", "live_bit(&w, bw, sign, 128)")
    change("return 0;", "return live_finish_word(bw, &w, 0);")
    change("return 1;", "return live_finish_word(bw, &w, 1);", 2)
    if "VP8PutBit" in code or code.count("return ") != 3:
        raise ValueError("unhandled operation in PutCoeffs")
    return '#include "writer.h"\n' + code


def install(folder, compare=False):
    frame, writer = folder / "frame.c", folder / "range.c"
    f, w = frame.read_text(), writer.read_text()
    original = extract(f, "static int PutCoeffs(", "\nstatic void CodeResiduals(")
    replacement = specialize(original)
    flush = extract(w, "static void Flush(", "\n}\n")
    carry = extract(flush + "\n}\n", "  if ((bits & 0xff) != 0xff)", "\n}\n")
    # Reuse libwebp's allocation, delayed 0xff and carry code verbatim.
    # None of that code examines the fields held in registers.
    if any("bw->" + field in carry for field in ("range", "nb_bits", "value")):
        raise ValueError("carry now uses the arithmetic state")
    emit = "void live_emit_byte(VP8BitWriter* bw, unsigned bits) {\n" + carry + "\n}\n"
    if compare:
        # Leave VP8PutBit, VP8PutBitUniform and the reference buffer handling
        # in the upstream archive. Compile just the new byte emitter here.
        (folder / "carry.c").write_text(w[:w.index(flush)] + emit)
        (folder / "compare.h").write_text(
            original + "\n" + replacement.replace("static int PutCoeffs(", "static int local_coeffs("))
    else:
        frame.write_text(f.replace(original, replacement))
        writer.write_text(w.replace(flush, emit + "\n" + flush.replace(carry, "  live_emit_byte(bw, bits);")))


def check_tables(path, lines):
    # The lookup-table model in Word.lean only applies to this C reference
    # when both arrays have the same values, including the 127 sentinel.
    source = path.read_text()
    tables = []
    for key in ("kNorm", "kNewRange"):
        tag = f"static const uint8_t {key}[128] = {{"
        block = extract(source, tag, "};")[len(tag):]
        values = [int(x) for x in re.sub(r"//[^\n]*", "", block).strip().rstrip(",").split(",")]
        if len(values) != 128:
            raise ValueError("unexpected length of " + key)
        tables.append(values)
    model = [tuple(map(int, line.split())) for line in lines]
    if model != list(zip(*tables)):
        raise ValueError("libwebp renormalization tables differ from the proof")
    print("Verified 128 pairs of normalization entries against the Lean model")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--check-tables":
        check_tables(Path(sys.argv[2]), sys.stdin)
    elif len(sys.argv) >= 2 and sys.argv[2:] in ([], ["--compare"]):
        install(Path(sys.argv[1]), len(sys.argv) == 3)
    else:
        raise SystemExit("usage: writer.py FOLDER [--compare] | --check-tables FILE")
