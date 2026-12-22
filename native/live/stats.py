"""Specialize only the private, already patched copy of libwebp 1.6 frame_enc.c."""
from pathlib import Path
import sys

path = Path(sys.argv[1])
text = path.read_text()


def change(before, after, count=1):
    global text
    if text.count(before) != count:
        raise ValueError(f"unrecognized libwebp sources at {before}")
    text = text.replace(before, after)


change("static int PutCoeffs(", '#include "residual.h"\n\nstatic int PutCoeffs(')
change("VP8SetResidualCoeffs(", "live_levels(", 9)
change("VP8RecordCoeffs(", "live_count(", 3)
change("          const int new_p = CalcTokenProba(nb, total);", """\
          if (total == 0) {
            // No observations: the extra 8-bit literal costs more than
            // any change to the update flag can save. Keep the prior.
            proba->coeffs[t][b][c][p] = old_p;
            size += VP8BitCost(0, update_proba);
            continue;
          }
          const int new_p = CalcTokenProba(nb, total);""")
path.write_text(text)
