/* search_cells.c: exhaustive search for closed complexes in a list of labelled 3-polytopes ("cells").
   Used by search_cells.py, which writes the list and compiles this file.

   usage: search_cells LIST F3 DMIN DMAX RULE SB SPLIT M I K2

   LIST   file: "n N K", then for every cell: vertex mask, size, number of 2-faces, number of proper faces,
          the keys of its 2-faces, and pairs (vertex mask, key) of its proper faces.  Two cells have the same
          key exactly for a common face; for a 2-face the key determines the cyclic order.
   F3     number of cells of a complex; every vertex 0, ..., n-1 must lie in DMIN to DMAX cells
   RULE   0: branch at an open 2-face through the smallest vertex that has one, with fewest candidates;
          1: branch at an open 2-face with fewest candidates
   SB     1: unused vertices are introduced in increasing order (they are interchangeable); 0: no such rule
   K2     0: the root is cell 0; the nodes at depth SPLIT are numbered, and only those with number % M == I
          are expanded.  K2 > 0: the roots are the pairs (cell 0, cell j), 1 <= j <= K2, with j % M == I, and
          the cells 1, ..., K2 are not used below the root.
   output: a line "SOL mask mask ..." for every closed complex, and a last line "DONE nodes solutions"     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXF 40
#define MAXV 16
static int n, N, K, W;
static int *cmask, *csize, *cnp, *cnf, (*cpoly)[12], (*cfm)[MAXF], (*cfk)[MAXF];
static int *polymask;
static u64 *compat, *polycells, *vertcells;
static int F3, DMIN, DMAX, RULE, SB, SPLIT, M, I;
static int maxsize = 0, minsize = 99, maxpoly = 0;
static int *cover;
static int deg[MAXV];
static int chosen[64], nch;
static int *openlist, nopen, *openpos;
static u64 nodes = 0, sols = 0, splitnodes = 0;

static int facekey(int c, int m) { for (int i = 0; i < cnf[c]; i++) if (cfm[c][i] == m) return cfk[c][i]; return -1; }
static inline int popand(const u64 *a, const u64 *b) { int s = 0; for (int i = 0; i < W; i++) s += __builtin_popcountll(a[i] & b[i]); return s; }

static void search(u64 *cand, int used)
{
    nodes++;
    if (M > 1 && nch == SPLIT) { u64 id = splitnodes++; if ((int)(id % (u64)M) != I) return; }
    int r = F3 - nch;
    if (r == 0) {
        if (nopen) return;
        for (int v = 0; v < n; v++) if (deg[v] < DMIN || deg[v] > DMAX) return;
        sols++;
        printf("SOL"); for (int i = 0; i < nch; i++) printf(" %d", cmask[chosen[i]]); printf("\n"); fflush(stdout);
        return;
    }
    if (nopen == 0) return;                 /* closed before all cells are placed: dual graph disconnected */
    if (nopen > r * maxpoly) return;        /* each new cell closes at most maxpoly open polygons */
    int need = 0, cap = 0;
    for (int v = 0; v < n; v++) {
        if (deg[v] > DMAX) return;
        if (deg[v] < DMIN) { need += DMIN - deg[v]; if (deg[v] + popand(cand, vertcells + (size_t)v * W) < DMIN) return; }
        cap += DMAX - deg[v];
    }
    if (need > r * maxsize || cap < r * minsize) return;
    int best = -1, bestc = 1 << 30, vsel = -1;
    if (RULE == 0) { int om = 0; for (int j = 0; j < nopen; j++) om |= polymask[openlist[j]]; vsel = __builtin_ctz(om); }
    for (int j = 0; j < nopen; j++) {
        int p = openlist[j];
        int c = popand(cand, polycells + (size_t)p * W);
        if (c == 0) return;                 /* an open polygon that cannot be closed */
        if (vsel >= 0 && !((polymask[p] >> vsel) & 1)) continue;
        if (c < bestc) { bestc = c; best = p; }
    }
    u64 *nc = malloc(sizeof(u64) * W);
    const u64 *pc = polycells + (size_t)best * W;
    for (int w = 0; w < W; w++) {
        u64 bits = cand[w] & pc[w];
        while (bits) {
            int c = w * 64 + __builtin_ctzll(bits); bits &= bits - 1;
            int newm = cmask[c] & ~used;
            if (SB && newm) { int u2 = used | newm; if (u2 & (u2 + 1)) continue; }  /* new vertices = lowest unused */
            const u64 *cc = compat + (size_t)c * W;
            for (int x = 0; x < W; x++) nc[x] = cand[x] & cc[x];
            nc[c >> 6] &= ~(1ULL << (c & 63));
            int ok = 1, touched[12], nt = 0;
            for (int i = 0; i < cnp[c]; i++) {
                int p = cpoly[c][i];
                if (cover[p] >= 2) ok = 0;
                cover[p]++; touched[nt++] = p;
                if (cover[p] == 1) { openpos[p] = nopen; openlist[nopen++] = p; }
                else if (cover[p] == 2) {
                    int pos = openpos[p], last = openlist[--nopen]; openlist[pos] = last; openpos[last] = pos; openpos[p] = -1;
                    const u64 *q = polycells + (size_t)p * W; for (int x = 0; x < W; x++) nc[x] &= ~q[x];
                }
            }
            for (int v = 0; v < n; v++) if ((cmask[c] >> v) & 1) {
                deg[v]++;
                if (deg[v] >= DMAX) { const u64 *q = vertcells + (size_t)v * W; for (int x = 0; x < W; x++) nc[x] &= ~q[x]; }
            }
            if (ok) {
                /* closed stars: a used vertex with no open polygon through it has its complete star
                   (the link of a vertex of a polytope is a connected closed surface) */
                int om = 0; for (int j = 0; j < nopen; j++) om |= polymask[openlist[j]];
                int cl = (used | cmask[c]) & ~om;
                for (int v = 0; v < n && ok; v++) if ((cl >> v) & 1) {
                    if (deg[v] < DMIN) ok = 0;
                    const u64 *q = vertcells + (size_t)v * W; for (int x = 0; x < W; x++) nc[x] &= ~q[x];
                }
            }
            if (ok) { chosen[nch++] = c; search(nc, used | cmask[c]); nch--; }
            for (int v = 0; v < n; v++) if ((cmask[c] >> v) & 1) deg[v]--;
            for (int i = nt - 1; i >= 0; i--) {
                int p = touched[i];
                if (cover[p] == 1) { int pos = openpos[p], last = openlist[--nopen]; openlist[pos] = last; openpos[last] = pos; openpos[p] = -1; }
                else if (cover[p] == 2) { openpos[p] = nopen; openlist[nopen++] = p; }
                cover[p]--;
            }
        }
    }
    free(nc);
}

static void add_root(int c, u64 *cand, int *used)
{
    for (int x = 0; x < W; x++) cand[x] &= compat[(size_t)c * W + x];
    for (int i = 0; i < cnp[c]; i++) {
        int p = cpoly[c][i];
        cover[p]++;
        if (cover[p] == 1) { openpos[p] = nopen; openlist[nopen++] = p; }
        else {
            int pos = openpos[p], last = openlist[--nopen]; openlist[pos] = last; openpos[last] = pos; openpos[p] = -1;
            const u64 *q = polycells + (size_t)p * W; for (int x = 0; x < W; x++) cand[x] &= ~q[x];
        }
    }
    for (int v = 0; v < n; v++) if ((cmask[c] >> v) & 1) deg[v]++;
    *used |= cmask[c]; chosen[nch++] = c;
}

int main(int argc, char **argv)
{
    if (argc != 11) { fprintf(stderr, "wrong number of arguments\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) return 2;
    F3 = atoi(argv[2]); DMIN = atoi(argv[3]); DMAX = atoi(argv[4]); RULE = atoi(argv[5]); SB = atoi(argv[6]);
    SPLIT = atoi(argv[7]); M = atoi(argv[8]); I = atoi(argv[9]);
    int K2 = atoi(argv[10]);
    if (fscanf(f, "%d %d %d", &n, &N, &K) != 3) return 3;
    W = (N + 63) / 64;
    cmask = malloc(sizeof(int) * N); csize = malloc(sizeof(int) * N);
    cnp = malloc(sizeof(int) * N); cnf = malloc(sizeof(int) * N);
    cpoly = malloc(sizeof(*cpoly) * N); cfm = malloc(sizeof(*cfm) * N); cfk = malloc(sizeof(*cfk) * N);
    polymask = calloc(K, sizeof(int));
    for (int c = 0; c < N; c++) {
        if (fscanf(f, "%d %d %d %d", &cmask[c], &csize[c], &cnp[c], &cnf[c]) != 4) return 3;
        if (cnp[c] > 12 || cnf[c] > MAXF) return 4;
        for (int i = 0; i < cnp[c]; i++) if (fscanf(f, "%d", &cpoly[c][i]) != 1) return 3;
        for (int i = 0; i < cnf[c]; i++) if (fscanf(f, "%d %d", &cfm[c][i], &cfk[c][i]) != 2) return 3;
        for (int i = 0; i < cnp[c]; i++) {
            int m = -1;
            for (int j = 0; j < cnf[c]; j++) if (cfk[c][j] == cpoly[c][i]) m = cfm[c][j];
            if (m < 0) return 5;
            polymask[cpoly[c][i]] = m;
        }
        if (csize[c] > maxsize) maxsize = csize[c];
        if (csize[c] < minsize) minsize = csize[c];
        if (cnp[c] > maxpoly) maxpoly = cnp[c];
    }
    fclose(f);
    compat = calloc((size_t)N * W, sizeof(u64)); polycells = calloc((size_t)K * W, sizeof(u64)); vertcells = calloc((size_t)n * W, sizeof(u64));
    for (int c = 0; c < N; c++) {
        for (int i = 0; i < cnp[c]; i++) polycells[(size_t)cpoly[c][i] * W + (c >> 6)] |= 1ULL << (c & 63);
        for (int v = 0; v < n; v++) if ((cmask[c] >> v) & 1) vertcells[(size_t)v * W + (c >> 6)] |= 1ULL << (c & 63);
    }
    /* two cells are compatible iff the intersection of their vertex sets is a proper face of both, the same face */
    for (int c = 0; c < N; c++) for (int d = c + 1; d < N; d++) {
        int s = cmask[c] & cmask[d], ok = 1;
        if (s) { int k1 = facekey(c, s); ok = (k1 >= 0 && k1 == facekey(d, s)); }
        if (ok) { compat[(size_t)c * W + (d >> 6)] |= 1ULL << (d & 63); compat[(size_t)d * W + (c >> 6)] |= 1ULL << (c & 63); }
    }
    cover = calloc(K, sizeof(int)); openlist = malloc(sizeof(int) * K); openpos = malloc(sizeof(int) * K);
    u64 *cand = malloc(sizeof(u64) * W);
    for (int j = K2 ? 1 : 0; j <= K2; j++) {
        if (K2 && j % M != I) continue;
        for (int x = 0; x < W; x++) cand[x] = ~0ULL;
        if (N & 63) cand[W - 1] = (1ULL << (N & 63)) - 1;
        for (int x = 1; x <= K2; x++) cand[x >> 6] &= ~(1ULL << (x & 63));
        memset(cover, 0, sizeof(int) * K); memset(deg, 0, sizeof(deg)); nopen = 0; nch = 0;
        int used = 0;
        add_root(0, cand, &used);
        if (K2) {
            if (!((compat[(size_t)j * W] >> 0) & 1)) return 6;
            add_root(j, cand, &used);
        }
        if (SB && (used & (used + 1))) return 8;
        search(cand, used);
    }
    printf("DONE %llu %llu\n", (unsigned long long)nodes, (unsigned long long)sols);
    return 0;
}
