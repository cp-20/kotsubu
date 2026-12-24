"""Turn a TrueType font into a table for text.c.

usage: font.py FONT.ttf LICENSE.txt OUT.h

It works for simple fonts: outlines without instructions or parts of other
glyphs, one table with pairs of letters, and no ligatures.
"""
import struct
import sys
import unicodedata
from pathlib import Path

LEAST = -1024       # of all coordinates. The most is LEAST + 4095.
ON, LAST = 1 << 24, 1 << 25


def tables(font):
    count = struct.unpack_from(">H", font, 4)[0]
    records = (struct.unpack_from(">4sLLL", font, 12 + 16 * i) for i in range(count))
    return {name.decode(): font[at:at + length] for name, _, at, length in records}


def characters(cmap):
    """The glyph of each character"""
    for i in range(struct.unpack_from(">H", cmap, 2)[0]):
        platform, encoding, at = struct.unpack_from(">HHL", cmap, 4 + 8 * i)
        if (platform, encoding) == (3, 1):
            break
    else:
        sys.exit("The font has no table of Unicode characters.")
    kind, _, _, twice = struct.unpack_from(">HHHH", cmap, at)
    assert kind == 4
    parts = twice // 2
    ends = at + 14
    starts, moves, offsets = ends + twice + 2, ends + 2 * twice + 2, ends + 3 * twice + 2
    found = {}
    for i in range(parts):
        end, start, move, offset = (struct.unpack_from(">H", cmap, base + 2 * i)[0] for base in (ends, starts, moves, offsets))
        for c in range(start, min(end, 0xFFFE) + 1):
            glyph = c
            if offset:
                glyph = struct.unpack_from(">H", cmap, offsets + 2 * i + offset + 2 * (c - start))[0]
                if not glyph:
                    continue
            glyph = glyph + move & 0xFFFF
            if glyph:
                found[c] = glyph
    return found


def contours(glyph):
    """Lists of (x, y, whether it is on the outline)"""
    if not glyph:
        return []
    count = struct.unpack_from(">h", glyph)[0]
    assert count > 0, "a glyph that is made of others"
    ends = struct.unpack_from(f">{count}H", glyph, 10)
    at = 10 + 2 * count
    at += 2 + struct.unpack_from(">H", glyph, at)[0]
    flags = []
    while len(flags) <= ends[-1]:
        flag, again = glyph[at], 0
        at += 1
        if flag & 8:
            again = glyph[at]
            at += 1
        flags += [flag] * (again + 1)
    ways = []
    for short, same in ((2, 16), (4, 32)):
        value, values = 0, []
        for flag in flags:
            if flag & short:
                value += glyph[at] if flag & same else -glyph[at]
                at += 1
            elif not flag & same:
                value += struct.unpack_from(">h", glyph, at)[0]
                at += 2
            values.append(value)
        ways.append(values)
    points = [(x, y, flag & 1) for x, y, flag in zip(*ways, flags)]
    return [points[start:end + 1] for start, end in zip((0, *(e + 1 for e in ends)), ends)]


def pack(contour):
    """Each contour starts with a point on the outline."""
    first = next((i for i, p in enumerate(contour) if p[2]), None)
    assert first is not None and len(contour) > 1
    packed = [x - LEAST | y - LEAST << 12 | (ON if on else 0) for x, y, on in contour[first:] + contour[:first]]
    assert all(0 <= v - LEAST < 4096 for p in contour for v in p[:2])
    packed[-1] |= LAST
    return packed


def pairs(kern):
    """How much closer two glyphs are to each other"""
    found, at = {}, 4
    for _ in range(struct.unpack_from(">H", kern, 2)[0]):
        _, length, coverage, count = struct.unpack_from(">HHHH", kern, at)
        assert coverage == 1
        for i in range(count):
            left, right, move = struct.unpack_from(">HHh", kern, at + 14 + 6 * i)
            found[left, right] = move
        at += length
    return found


def array(kind, name, size, values):
    lines, line = [], "\t"
    for v in values:
        item = f"{v},"
        if len(line) + len(item) > 150:
            lines.append(line)
            line = "\t"
        line += item
    lines.append(line)
    return f"static const {kind} {name}[{size}] = {{\n" + "\n".join(lines) + "\n};\n"


def main(font, license_text, out):
    data = tables(Path(font).read_bytes())
    assert not {"GSUB", "GPOS"} & set(data), "a font with rules for other letters"
    head, hhea, os2, post = data["head"], data["hhea"], data["OS/2"], data["post"]
    long = struct.unpack_from(">h", head, 50)[0]
    size = 4 if long else 2
    loca = [v * (1 if long else 2) for v in struct.unpack(f">{len(data['loca']) // size}{'L' if long else 'H'}", data["loca"])]
    given = characters(data["cmap"])
    # Combining marks would need a place above or below the letter before them.
    known = [c for c in sorted(given) if not unicodedata.combining(chr(c))]
    number = {given[c]: i for i, c in enumerate(known)}
    assert len(number) == len(known) < 255, "one glyph for several characters, or too many"
    widths = struct.unpack_from(">H", hhea, 34)[0]
    points, starts = [], [0]
    for c in known:
        for contour in contours(data["glyf"][loca[given[c]]:loca[given[c] + 1]]):
            points += pack(contour)
        starts.append(len(points))
    close = sorted((number[a], number[b], move) for (a, b), move in pairs(data["kern"]).items() if a in number and b in number)
    edges = [sum(p[0] < i for p in close) for i in range(len(known) + 1)]
    every = [p for c in known for contour in contours(data["glyf"][loca[given[c]]:loca[given[c] + 1]]) for p in contour]
    signed = lambda table, at: struct.unpack_from(">h", table, at)[0]
    values = {
        "UNITS": struct.unpack_from(">H", head, 18)[0], "GLYPHS": len(known), "POINTS": len(points), "PAIRS": len(close),
        "ASCENT": signed(hhea, 4), "DESCENT": signed(hhea, 6), "X_HEIGHT": signed(os2, 86),
        "UNDERLINE": signed(post, 8), "THICKNESS": signed(post, 10), "STRIKE": signed(os2, 28),
        "LOWERED": signed(os2, 16), "RAISED": signed(os2, 24), "LEAST": LEAST,
        # A box around all glyphs
        "LEFT": min(p[0] for p in every), "RIGHT": max(p[0] for p in every),
        "BOTTOM": min(p[1] for p in every), "TOP": max(p[1] for p in every),
    }
    notice = Path(license_text).read_text().split("\n")[0].strip()
    Path(out).write_text(
        "/* Made by font.py from a font under the SIL Open Font License, version 1.1.\n"
        f" * {notice} */\n#pragma once\n#include <stdint.h>\n\n"
        "enum {\n" + "".join(f"\tFONT_{k} = {v},\n" for k, v in values.items()) + "};\n"
        + array("uint16_t", "font_characters", "FONT_GLYPHS", known)
        + array("uint16_t", "font_widths", "FONT_GLYPHS",
                [struct.unpack_from(">H", data["hmtx"], 4 * min(given[c], widths - 1))[0] for c in known])
        + array("uint16_t", "font_starts", "FONT_GLYPHS + 1", starts)
        + array("uint32_t", "font_points", "FONT_POINTS", points)
        + array("uint16_t", "font_edges", "FONT_GLYPHS + 1", edges)
        + array("uint8_t", "font_next", "FONT_PAIRS", [b for _, b, _ in close])
        + array("int16_t", "font_moves", "FONT_PAIRS", [move for _, _, move in close]))


if __name__ == "__main__":
    main(*sys.argv[1:])
