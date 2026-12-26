// Counts what is in the compressed pixels of PNG files: blocks, literals, matches, bits.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint8_t *z; static size_t zn; static uint64_t pos;
static unsigned bits(int n) { unsigned v = 0; for (int i = 0; i < n; i++, pos++) v |= (pos >> 3 < zn ? z[pos >> 3] >> (pos & 7) & 1u : 0) << i; return v; }
typedef struct { uint16_t count[16], symbol[288]; } H;
static void build(H *h, const uint8_t *len, int n) { uint16_t at[16] = { 0 }; memset(h, 0, sizeof *h); for (int i = 0; i < n; i++) h->count[len[i]]++; h->count[0] = 0; for (int i = 1; i < 15; i++) at[i + 1] = at[i] + h->count[i]; for (int i = 0; i < n; i++) if (len[i]) h->symbol[at[len[i]]++] = i; }
static int sym(H *h) { int code = 0, first = 0, index = 0; for (int l = 1; l < 16; l++) { code |= bits(1); int c = h->count[l]; if (code - c < first) return h->symbol[index + code - first]; index += c; first = (first + c) << 1; code <<= 1; } return -1; }
int main(int argc, char **argv) {
    static const uint8_t le[] = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0}, de[] = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13}, order[] = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};
    static const uint16_t lb[] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258};
    for (int a = 1; a < argc; a++) {
        FILE *f = fopen(argv[a], "rb"); fseek(f, 0, SEEK_END); size_t n = ftell(f); rewind(f); uint8_t *d = malloc(n); if (fread(d, 1, n, f) != n) return 1; fclose(f);
        z = malloc(n); zn = 0; for (size_t at = 8; at + 12 <= n;) { size_t len = (size_t)d[at] << 24 | d[at + 1] << 16 | d[at + 2] << 8 | d[at + 3]; if (!memcmp(d + at + 4, "IDAT", 4)) { memcpy(z + zn, d + at + 8, len); zn += len; } at += 12 + len; }
        pos = 16; long blocks = 0, stored = 0, lit = 0, match = 0, bytes = 0, litbits = 0, matchbits = 0, headbits = 0, big = 0;
        for (int last = 0; !last;) {
            last = bits(1); int kind = bits(2); blocks++; H L, D; uint8_t len[320] = { 0 };
            if (kind == 0) { pos = (pos + 7) & ~7ull; unsigned m = bits(16); bits(16); pos += 8ull * m; bytes += m; stored++; continue; }
            if (kind == 1) { for (int i = 0; i < 288; i++) len[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8; build(&L, len, 288); memset(len, 5, 30); build(&D, len, 30); }
            else { uint64_t s = pos; int nl = bits(5) + 257, nd = bits(5) + 1, nc = bits(4) + 4; uint8_t cl[19] = { 0 }; for (int i = 0; i < nc; i++) cl[order[i]] = bits(3); H C; build(&C, cl, 19);
                for (int i = 0; i < nl + nd;) { int s2 = sym(&C); if (s2 < 16) len[i++] = s2; else { int r = s2 == 16 ? 3 + bits(2) : s2 == 17 ? 3 + bits(3) : 11 + bits(7), v = s2 == 16 ? len[i - 1] : 0; while (r--) len[i++] = v; } }
                build(&L, len, nl); build(&D, len + nl, nd); headbits += pos - s; }
            long t0 = lit + match;
            for (;;) { uint64_t s = pos; int c = sym(&L); if (c < 0) return 2; if (c == 256) break; if (c < 256) { lit++; bytes++; litbits += pos - s; } else { int l = lb[c - 257] + bits(le[c - 257]); int q = sym(&D); bits(de[q]); match++; bytes += l; matchbits += pos - s; } }
            if (lit + match - t0 > 8000) big++;
        }
        printf("%s: %.2f MB → %.1f MB, %ld blocks (%ld stored, %ld over 8000 tokens), heads %.1f %%, %.0f k literals (%.1f bits), %.0f k matches (%.1f bits, %.1f bytes)\n", strstr(argv[a], "screens"), zn / 1e6, bytes / 1e6, blocks, stored, big, 100. * headbits / pos, lit / 1e3, lit ? (double)litbits / lit : 0, match / 1e3, match ? (double)matchbits / match : 0, match ? (double)(bytes - lit) / match : 0);
        free(d); free(z);
    }
}
