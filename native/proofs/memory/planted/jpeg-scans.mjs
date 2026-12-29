// Mistakes in the tables and loops for the scans of progressive JPEG files, see ../planted.mjs
const scans = "jpeg-scans.h", reader = "jpeg-reader.c";
export default [
    ["the codes behind the first one keep their old places", scans, "fine_sum", "FINE_NEW(behind) << passed & 0xffff", "FINE_NEW(behind) & 0xffff"],
    ["a sum forgets the bits of its first code", scans, "fine_sum", "FINE_ENDS(behind), passed + more, all);", "FINE_ENDS(behind), passed + more, (int) (behind & 63));"],
    ["one block too few ends", scans, "fine_step", "0 : fine_entry(0, 0, (1u << more) +", "0 : fine_entry(0, 0, (1u << more) - (more > 0) +"],
    ["the tables for fewer bits are written over", scans, "fine_level", "fine_steps[(1 << bits) + i] =", "fine_steps[(1 << (bits - (bits > 1))) + i] ="],
    ["a second coefficient is one place too near", scans, "rough_sum", "run + 1 + (ROUGH_FIRST(behind) & 15)", "run + (ROUGH_FIRST(behind) & 15)"],
    ["two coefficients change their places", scans, "rough_sum", "rough_entry(second << 16 | value,", "rough_entry(value << 16 | second,"],
    ["a table with single coefficients has two of them", scans, "singles_level", "rough_step(ac[i << (AC_BITS - bits)], bits, i, 0)", "rough_step(ac[i << (AC_BITS - bits)], bits, i, 1)"],
    ["a pair of first coefficients is behind the end of its table", scans, "pair_table", "t + (at & -step);", "t + at;"],
    ["a scan has more tables of pairs than there are", reader, "fill_tables", "pair_table(scan_pairs[THE_SLOT], t->ac", "pair_table(scan_pairs[THE_SLOT + 1], t->ac"],
    ["two first coefficients are read where only one is left", reader, "first_mcu", "for (; i < lumas - 1; i += 2)", "for (; i < lumas; i += 2)"],
    // Blocks with six samples in each direction
    ["a small block has six samples in each direction", reader, "choose_size", "c->size = planes && samples == 8 &&", "c->size = planes && samples >= 4 &&"],
    ["six rows of a block are eight", "jpeg-pixels.h", "inverse_6", "for (int i = 0; i < 6; i += 2)\n\t\tLOOP(writes(i, whole(out)) keeps(i >= 0 && i <= 6 &&", "for (int i = 0; i < 8; i += 2)\n\t\tLOOP(writes(i, whole(out)) keeps(i >= 0 && i <= 8 &&"],
    ["the zeros are listed for more coefficients than there are", reader, "codes_between", "in_front = last_known - first - (all - 1);", "in_front = last_known + 64 - first - (all - 1);"],
    ["a look-up doesn't get ahead", reader, "codes_behind", "\t\tk += FINE_PASSED(e);\n", "\t\tk += FINE_PASSED(e) - 1;\n"],
    ["behind the last new coefficient, a place outside of the table is read", reader, "store_next", "__builtin_ctzll(set) : 64;", "__builtin_ctzll(set) : 640;"],
];
