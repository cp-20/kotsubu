// Mistakes in the program which says what the bytes of a JPEG scan are, with the module of Lean that has to refuse each one: see ../planted.mjs
export default [
    ["a 255 with its zero counts twice", "proofs/memory/jpeg-scan.h", "Spec.JpegScanSame", "\t\tsaid_scan.passed++;\n", "\t\tsaid_scan.passed += 2;\n"],
    ["a segment begins with the bytes of the one before", "proofs/memory/jpeg-scan.h", "Spec.JpegScanSame", "\t\tsaid_scan.first = said_scan.passed;\n", ""],
    ["restart markers count from 0 to 3", "proofs/memory/jpeg-scan.h", "Spec.JpegScanSame", "0xd0 + said_scan.marks % 8", "0xd0 + said_scan.marks % 4"],
    ["two waves change places in the figure", "proofs/memory/jpeg-waves.h", "Spec.JpegWaves", "\t0, 1, 5, 6,", "\t0, 5, 1, 6,"],
    ["the sum of another component grows", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "said_walk.sum[component & 3]", "said_walk.sum[component & 1]"],
    ["an MCU has one block more", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "if (said_walk.part < parts)", "if (said_walk.part <= parts)"],
    ["a block begins one bit behind the last one", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "said_walk.bit = end;", "said_walk.bit = end + 1;"],
    ["a row leaves one out", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "said_walk.y++;", "said_walk.y += 2;"],
    ["all MCUs are in one column", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "\tsaid_walk.x++;\n", ""],
    ["a restart marker leaves a sum", "proofs/memory/jpeg-walk.h", "Spec.JpegOrder", "\tsaid_walk.sum[2] = 0;\n\tsaid_walk.sum[3] = 0;\n\tsaid_walk.done = 0;\n", "\tsaid_walk.sum[3] = 0;\n\tsaid_walk.done = 0;\n"],
];
