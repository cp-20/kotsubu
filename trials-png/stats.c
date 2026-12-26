// What is in compressed streams: tokens, look-ups with pairs of 11 and 12 bits, runs of literals, matches, blocks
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
    static const uint16_t lb[] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258}, db[] = {1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577};
    printf("%-9s %6s %6s %5s %6s %6s | %5s %5s %5s | %5s %5s %5s %5s | %5s %5s %5s %5s\n", "file", "klit", "kmatch", "MB", "blocks", "big", "bit/l", "bit/m", "run", "len", ">16", ">32", "d<16", "look", "look12", "one", "big%");
    for (int a = 1; a < argc; a++) {
        FILE *f = fopen(argv[a], "rb"); fseek(f, 0, SEEK_END); zn = ftell(f); rewind(f); z = malloc(zn); if (fread(z, 1, zn, f) != zn) return 1; fclose(f);
        pos = 16; long blocks = 0, lit = 0, match = 0, bytes = 0, litbits = 0, matchbits = 0, big = 0, over16 = 0, over32 = 0, near = 0, look = 0, look12 = 0, one = 0, runs = 0, bigtokens = 0;
        for (int last = 0; !last;) {
            last = bits(1); int kind = bits(2); blocks++; H L, D; uint8_t len[320] = { 0 };
            if (kind == 0) { pos = (pos + 7) & ~7ull; unsigned m = bits(16); bits(16); pos += 8ull * m; bytes += m; continue; }
            if (kind == 1) { for (int i = 0; i < 288; i++) len[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8; build(&L, len, 288); memset(len, 5, 30); build(&D, len, 30); }
            else { int nl = bits(5) + 257, nd = bits(5) + 1, nc = bits(4) + 4; uint8_t cl[19] = { 0 }; for (int i = 0; i < nc; i++) cl[order[i]] = bits(3); H C; build(&C, cl, 19);
                for (int i = 0; i < nl + nd;) { int s2 = sym(&C); if (s2 < 16) len[i++] = s2; else { int r = s2 == 16 ? 3 + bits(2) : s2 == 17 ? 3 + bits(3) : 11 + bits(7), v = s2 == 16 ? len[i - 1] : 0; while (r--) len[i++] = v; } }
                build(&L, len, nl); build(&D, len + nl, nd); }
            long t0 = lit + match; int held = 0, held12 = 0, before = 0;
            for (;;) { uint64_t s = pos; int c = sym(&L); if (c < 0) return 2; if (c == 256) break;
                if (c < 256) { int n = pos - s; lit++; bytes++; litbits += n; if (held && held + n <= 11) held = 0; else { look++; held = n; } if (held12 && held12 + n <= 12) held12 = 0; else { look12++; held12 = n; } before = 1; }
                else { int l = lb[c - 257] + bits(le[c - 257]); int q = sym(&D); int d = db[q] + bits(de[q]); int n = pos - s; match++; runs += before; before = 0; bytes += l; matchbits += n; over16 += l > 16; over32 += l > 32; near += d < 16; held = held12 = 0; look++; look12++; one += n - de[q] <= 11 && l <= 16 && d >= l; } }
            if (lit + match - t0 > 8000) big++, bigtokens += lit + match - t0;
        }
        char *name = strrchr(argv[a], '/') + 1; double m = match ? match : 1;
        printf("%-9s %6.0f %6.0f %5.1f %6ld %6ld | %5.1f %5.1f %5.1f | %5.1f %5.2f %5.2f %5.2f | %5.0f %5.0f %5.2f %5.0f\n", name, lit / 1e3, match / 1e3, bytes / 1e6, blocks, big, lit ? (double) litbits / lit : 0, matchbits / m, lit / m, (bytes - lit) / m, over16 / m, over32 / m, near / m, look / 1e3, look12 / 1e3, one / m, 100. * bigtokens / (lit + match + 1));
        free(z);
    }
}
