/* scan366.c -- an independently written check of the finite-search hypothesis of the Erdos 366 project.
 *
 * Statement checked (Lean name Weighted93.Predecessors200):
 *     for all integers x, y, z > 0 with y*z squarefree, 1 < x^3 y^4 z^5 and x^6 y^11 z^16 <= 2^200,
 *     the integer  b = x^3 y^4 z^5 - 1  is not powerful
 * (b is powerful when p | b implies p^2 | b for every prime p).
 *
 * Author: Claude.  Written from the statement alone, without reading or reusing any program of the
 * package.  The list of rows (y, z, largest x) is produced by make_jobs.py in exact integer arithmetic.
 *
 * For a row put k = y^4 z^5 and f(x) = k x^3 - t, with t = 1 (t = -1 is used only for controls).
 * Let L be an integer with (L+1)^5 > f(x) for every x of the row.
 *
 *   (1) If some prime p <= L divides f(x) exactly once, f(x) is not powerful.
 *   (2) Otherwise remove from f(x) every prime p <= L.  The cofactor c has only prime factors > L and
 *       c < (L+1)^5, so c has at most four prime factors counted with multiplicity.  A powerful number
 *       of that kind is 1, p^2, p^3, p^4 or p^2 q^2: it is 1, a square or a cube.  Hence
 *       f(x) is powerful  <=>  c = 1, or c is a perfect square, or c is a perfect cube.
 *
 * Two methods implement this.
 *   method 1 (direct): trial division of f(x) by all primes <= L, one x at a time.
 *   method 0 (sieve):  for every prime p <= L, the x with p | f(x) are the roots of k x^3 = t mod p, and
 *       those with p^2 | f(x) are their lifts mod p^2.  A segmented sieve marks the x where some p divides
 *       f(x) exactly once, and records for the other x the product d of the primes with p^2 | f(x).
 *       For an unmarked x the cofactor is f(x) with every prime of d removed.
 * Soundness of method 0 needs ALL roots mod p.  For p < 50 the residues mod p^2 are classified by direct
 * evaluation.  For p >= 50 each root found is checked by substitution, and the number of roots is checked
 * against the theory: one root if p = 2 mod 3; three or none if p = 1 mod 3, according to whether k is a
 * cube mod p.  A cubic congruence has no further roots.  Each lift mod p^2 is checked by substitution, and
 * for every unmarked x the program checks that d^2 divides f(x).
 *
 * Every failed internal check aborts the program.  Arithmetic: f(x) < 2^100 in unsigned 128-bit integers.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;

#define PMAX (1u << 20)            /* every L in the job list is below 2^20 */
#define SEG  (1u << 17)            /* sieve segment length */
#define SMALLP 50                  /* primes below this are handled by direct classification mod p^2 */

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "INTERNAL CHECK FAILED: %s (line %d)\n", msg, __LINE__); exit(3); } } while (0)

static u32 *primes; static int nprimes;
static u32 *two64;                 /* 2^64 mod p */
static u32 *inv3;                  /* inverse of 3 mod p, p != 3 */
static u32 *sy_e, *sy_3e, *sy_z, *sy_w, *sy_u;   /* data for p = 1 mod 3: p-1 = 3^e m, z of order 3^e, w = z^(3^(e-1)), 3u = 1 mod m */

static inline u64 mulmod(u64 a, u64 b, u64 p) { return a * b % p; }           /* a, b < p < 2^21 */
static u64 powmod(u64 a, u64 e, u64 p) { u64 r = 1 % p; a %= p; while (e) { if (e & 1) r = mulmod(r, a, p); a = mulmod(a, a, p); e >>= 1; } return r; }

static void setup(void) {
    unsigned char *comp = calloc(PMAX + 1, 1);
    for (u32 i = 2; (u64)i * i <= PMAX; i++) if (!comp[i]) for (u32 j = i * i; j <= PMAX; j += i) comp[j] = 1;
    nprimes = 0; for (u32 i = 2; i <= PMAX; i++) if (!comp[i]) nprimes++;
    CHECK(nprimes == 82025, "number of primes below 2^20");
    primes = malloc(nprimes * sizeof(u32)); int n = 0;
    for (u32 i = 2; i <= PMAX; i++) if (!comp[i]) primes[n++] = i;
    free(comp);
    two64 = malloc(nprimes * sizeof(u32)); inv3 = calloc(nprimes, sizeof(u32));
    sy_e = calloc(nprimes, sizeof(u32)); sy_3e = calloc(nprimes, sizeof(u32)); sy_z = calloc(nprimes, sizeof(u32));
    sy_w = calloc(nprimes, sizeof(u32)); sy_u = calloc(nprimes, sizeof(u32));
    for (int i = 0; i < nprimes; i++) {
        u64 p = primes[i];
        two64[i] = (u32)((((u128)1) << 64) % p);
        if (p != 3) { inv3[i] = (u32)((p % 3 == 1) ? (2 * p + 1) / 3 : (p + 1) / 3); CHECK(3 * (u64)inv3[i] % p == 1, "inverse of 3"); }
        if (p % 3 == 1) {
            u64 m = p - 1, e = 0, t3 = 1; while (m % 3 == 0) { m /= 3; e++; t3 *= 3; }
            u64 g = 2; while (powmod(g, (p - 1) / 3, p) == 1) g++;
            u64 z = powmod(g, m, p), w = powmod(z, t3 / 3, p);
            CHECK(w != 1 && mulmod(mulmod(w, w, p), w, p) == 1, "primitive cube root of unity");
            u64 u = (m % 3 == 1) ? (2 * m + 1) / 3 : (m + 1) / 3; CHECK(3 * u % m == 1 % m, "inverse of 3 mod m");
            sy_e[i] = (u32)e; sy_3e[i] = (u32)t3; sy_z[i] = (u32)z; sy_w[i] = (u32)w; sy_u[i] = (u32)u;
        }
    }
}

static inline u32 mod_small(u128 c, int i) {                                   /* c mod primes[i] */
    u64 p = primes[i]; return (u32)(((u64)(c >> 64) % p * two64[i] + (u64)c % p) % p);
}

/* All roots r in [0,p) of k r^3 = t (mod p), for p = primes[i] >= 5 not dividing k.  Returns their number. */
static int cube_roots(int i, u64 kp, int t, u64 r[3]) {
    u64 p = primes[i]; int n;
    if (p % 3 == 2) {
        u64 E = (2 * p - 1) / 3;                                              /* k^(-E) is the cube root of 1/k */
        r[0] = powmod(kp, (p - 1) - E, p); n = 1;
    } else {
        if (powmod(kp, (p - 1) / 3, p) != 1) return 0;                        /* k is not a cube: no root */
        u64 e = sy_e[i], t3 = sy_3e[i], z = sy_z[i], w = sy_w[i], u = sy_u[i];
        u64 x0 = powmod(kp, (p - 1) - u % (p - 1), p);                        /* k^(-u) */
        u64 ts = mulmod(mulmod(mulmod(x0, x0, p), x0, p), kp, p);             /* x0^3 k, in the group generated by z^3 */
        u64 nlog = 0, pw = 1;                                                 /* find nlog with z^nlog = ts */
        for (u64 j = 0; j < e; j++) {
            u64 cur = mulmod(ts, powmod(z, (t3 - nlog % t3) % t3, p), p);
            u64 ex = 1; for (u64 q = j + 1; q < e; q++) ex *= 3;
            u64 h = powmod(cur, ex, p); u64 dgt;
            if (h == 1) dgt = 0; else if (h == w) dgt = 1; else { CHECK(h == mulmod(w, w, p), "discrete logarithm digit"); dgt = 2; }
            nlog += dgt * pw; pw *= 3;
        }
        CHECK(nlog % 3 == 0, "logarithm divisible by 3");
        r[0] = mulmod(x0, powmod(z, (t3 - nlog / 3 % t3) % t3, p), p);
        r[1] = mulmod(r[0], w, p); r[2] = mulmod(r[1], w, p); n = 3;
    }
    u64 tm = (t == 1) ? 1 : p - 1;
    for (int q = 0; q < n; q++) {
        if (t != 1) r[q] = (p - r[q]) % p;
        CHECK(mulmod(kp, mulmod(mulmod(r[q], r[q], p), r[q], p), p) == tm, "root mod p");
    }
    if (n == 3) CHECK(r[0] != r[1] && r[1] != r[2] && r[0] != r[2], "three distinct roots");
    return n;
}

/* The lift R in [0,p^2) of the root r: k R^3 = t (mod p^2). */
static u64 lift(int i, u128 k, u64 r, int t) {
    u64 p = primes[i], p2 = p * p, k2 = (u64)(k % p2);
    u64 tm = (t == 1) ? 1 : p2 - 1;
    u64 F = (u64)(((u128)k2 * (r * r * r % p2) + (p2 - tm)) % p2);            /* k r^3 - t mod p^2 */
    CHECK(F % p == 0, "root before lifting");
    u64 tr = (t == 1) ? r : p - r;                                            /* 1/(3 k r^2) = t r / 3 mod p */
    u64 delta = mulmod(F / p, mulmod(tr, inv3[i], p), p);
    u64 R = r + p * ((p - delta) % p);
    u64 R3 = (u64)((u128)((u128)R * R % p2) * R % p2);
    CHECK((u64)((u128)k2 * R3 % p2) == tm, "lift mod p^2");
    return R;
}

static inline int is_square(u128 c) {
    static const u64 ok64 = (1ULL<<0)|(1ULL<<1)|(1ULL<<4)|(1ULL<<9)|(1ULL<<16)|(1ULL<<17)|(1ULL<<25)|(1ULL<<33)|(1ULL<<36)|(1ULL<<41)|(1ULL<<49)|(1ULL<<57);
    if (!((ok64 >> ((u64)c & 63)) & 1)) return 0;
    u64 r = (u64)sqrtl((long double)c);
    while ((u128)r * r > c) r--;
    while ((u128)(r + 1) * (r + 1) <= c) r++;
    return (u128)r * r == c;
}
static inline int is_cube(u128 c) {
    u64 m63 = (((u64)(c >> 64) % 63) * 16 + (u64)c % 63) % 63;                 /* 2^64 = 16 mod 63 */
    u64 m7 = m63 % 7, m9 = m63 % 9;
    if (!(m7 == 0 || m7 == 1 || m7 == 6) || !(m9 == 0 || m9 == 1 || m9 == 8)) return 0;
    u64 r = (u64)cbrtl((long double)c);
    while ((u128)r * r * r > c) r--;
    while ((u128)(r + 1) * (r + 1) * (r + 1) <= c) r++;
    return (u128)r * r * r == c;
}
static inline int cofactor_powerful(u128 c) { return c == 1 || is_square(c) || is_cube(c); }

static inline u64 gcd64(u64 a, u64 b) { while (b) { u64 r = a % b; a = b; b = r; } return a; }

typedef struct { u128 k; u64 lo, hi; u32 L; int t, method; u64 y, z; } job_t;
typedef struct { u64 cand, surv, hits; u64 hitx[8]; } res_t;

static inline u128 fval(u128 k, u64 x, int t) { u128 v = k * ((u128)x * x * x); return (t == 1) ? v - 1 : v + 1; }

static void record_hit(res_t *R, u64 x) { if (R->hits < 8) R->hitx[R->hits] = x; R->hits++; }

/* method 1 */
static void run_direct(const job_t *J, res_t *R) {
    int np = 0; while (np < nprimes && primes[np] <= J->L) np++;
    for (u64 x = J->lo; x <= J->hi; x++) {
        u128 c = fval(J->k, x, J->t); CHECK(c > 0, "positive value");
        R->cand++;
        int single = 0;
        for (int i = 0; i < np && !single; i++) {
            if (mod_small(c, i) == 0) {
                u64 p = primes[i]; c /= p;
                if (mod_small(c, i) != 0) single = 1;
                else do c /= p; while (mod_small(c, i) == 0);
            }
        }
        if (single) continue;
        R->surv++;
        if (cofactor_powerful(c)) record_hit(R, x);
    }
}

/* method 0 */
typedef struct { u64 nextA, nextB; u32 p; } big_t;
typedef struct { u64 next, step; u32 p; int sq; } small_t;

static void run_sieve(const job_t *J, res_t *R, unsigned char *killed, u64 *d) {
    int np = 0; while (np < nprimes && primes[np] <= J->L) np++;
    big_t *big = malloc((size_t)3 * (np + 1) * sizeof(big_t)); int nbig = 0;
    small_t *sm = malloc(8192 * sizeof(small_t)); int nsm = 0;
    u128 k = J->k; int t = J->t; u64 lo = J->lo;
    for (int i = 0; i < np; i++) {
        u64 p = primes[i], p2 = p * p;
        if (p < SMALLP) {                                                      /* classify every residue mod p^2 directly */
            u64 k2 = (u64)(k % p2), tm = (t == 1) ? 1 : p2 - 1;
            for (u64 rho = 0; rho < p2; rho++) {
                u64 v = (k2 * (rho * rho % p2 * rho % p2) + (p2 - tm)) % p2;
                if (v % p != 0) continue;
                CHECK(nsm < 8192, "small stream table");
                sm[nsm].p = (u32)p; sm[nsm].step = p2; sm[nsm].sq = (v == 0);
                sm[nsm].next = lo + ((rho + p2 - lo % p2) % p2); nsm++;
            }
        } else {
            u64 kp = mod_small(k, i); if (kp == 0) continue;                   /* p | k: p never divides k x^3 - t */
            u64 r[3]; int n = cube_roots(i, kp, t, r);
            for (int q = 0; q < n; q++) {
                u64 Rl = lift(i, k, r[q], t);
                big[nbig].p = (u32)p;
                big[nbig].nextA = lo + ((r[q] + p - lo % p) % p);
                big[nbig].nextB = lo + ((Rl + p2 - lo % p2) % p2); nbig++;
            }
        }
    }
    for (u64 s = lo; s <= J->hi; s += SEG) {
        u64 e = s + SEG; if (e > J->hi + 1 || e < s) e = J->hi + 1;            /* segment [s, e) */
        u64 len = e - s;
        memset(killed, 0, len); for (u64 q = 0; q < len; q++) d[q] = 1;
        for (int j = 0; j < nsm; j++) {
            u64 x = sm[j].next, st = sm[j].step;
            if (sm[j].sq) for (; x < e; x += st) d[x - s] *= sm[j].p;
            else for (; x < e; x += st) killed[x - s] = 1;
            sm[j].next = x;
        }
        for (int j = 0; j < nbig; j++) {
            u64 x = big[j].nextA;
            if (x >= e) continue;
            u64 p = big[j].p, nb = big[j].nextB;
            for (; x < e; x += p) {
                if (x == nb) { d[x - s] *= p; nb += p * p; } else killed[x - s] = 1;
            }
            big[j].nextA = x; big[j].nextB = nb;
        }
        R->cand += len;
        for (u64 q = 0; q < len; q++) {
            if (killed[q]) continue;
            u64 x = s + q; u128 c = fval(k, x, t); CHECK(c > 0, "positive value");
            R->surv++;
            u64 dd = d[q];
            if (dd > 1) {
                u128 d2 = (u128)dd * dd; CHECK(c % d2 == 0, "d^2 divides the value");
                c /= d2;
                for (;;) { u64 g = gcd64((u64)(c % dd), dd); if (g == 1) break; c /= g; }
            }
            if (cofactor_powerful(c)) record_hit(R, x);
        }
    }
    free(big); free(sm);
}

static u128 parse_u128(const char *s) { u128 v = 0; for (; *s >= '0' && *s <= '9'; s++) v = v * 10 + (u128)(*s - '0'); return v; }

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s jobs.txt results.txt [first last]\n", argv[0]); return 2; }
    setup();
    FILE *fj = fopen(argv[1], "r"); CHECK(fj, "open jobs");
    size_t cap = 1 << 16, nj = 0; job_t *jobs = malloc(cap * sizeof(job_t));
    char kbuf[64]; int method, t; unsigned long long y, z, lo, hi; unsigned L;
    while (fscanf(fj, "%d %d %llu %llu %63s %llu %llu %u", &method, &t, &y, &z, kbuf, &lo, &hi, &L) == 8) {
        if (nj == cap) { cap *= 2; jobs = realloc(jobs, cap * sizeof(job_t)); }
        job_t *J = &jobs[nj++]; J->method = method; J->t = t; J->y = y; J->z = z; J->k = parse_u128(kbuf); J->lo = lo; J->hi = hi; J->L = L;
        CHECK(L < PMAX && lo >= 1 && lo <= hi && (t == 1 || t == -1) && (method == 0 || method == 1), "job line");
        /* (L+1)^5 must exceed the largest value of the job, and that value must be below 2^100 */
        u128 top = J->k * ((u128)hi * hi * hi) + 1; CHECK((top >> 101) == 0, "value below 2^101");
        u128 l1 = (u128)L + 1; CHECK(l1 * l1 * l1 * l1 * l1 > top, "(L+1)^5 exceeds every value of the job");
    }
    fclose(fj);
    long first = 0, last = (long)nj - 1;
    if (argc >= 5) { first = atol(argv[3]); last = atol(argv[4]); if (last > (long)nj - 1) last = (long)nj - 1; }
    res_t *res = calloc(nj, sizeof(res_t));
    FILE *fo = fopen(argv[2], "a"); CHECK(fo, "open results");
    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        unsigned char *killed = malloc(SEG); u64 *d = malloc(SEG * sizeof(u64));
        #pragma omp for schedule(dynamic, 1)
        for (long j = first; j <= last; j++) {
            if (jobs[j].method == 1) run_direct(&jobs[j], &res[j]); else run_sieve(&jobs[j], &res[j], killed, d);
            #pragma omp critical
            {
                fprintf(fo, "%ld %d %d %llu %llu %llu %llu %llu %llu %llu", j, jobs[j].method, jobs[j].t, (unsigned long long)jobs[j].y, (unsigned long long)jobs[j].z,
                        (unsigned long long)jobs[j].lo, (unsigned long long)jobs[j].hi,
                        (unsigned long long)res[j].cand, (unsigned long long)res[j].surv, (unsigned long long)res[j].hits);
                for (u64 q = 0; q < res[j].hits && q < 8; q++) fprintf(fo, " %llu", (unsigned long long)res[j].hitx[q]);
                fprintf(fo, "\n"); fflush(fo);
            }
        }
        free(killed); free(d);
    }
    u64 cand = 0, surv = 0, hits = 0;
    for (long j = first; j <= last; j++) { cand += res[j].cand; surv += res[j].surv; hits += res[j].hits; }
    fclose(fo);
    printf("jobs %ld..%ld: candidates %llu, unmarked %llu, powerful values %llu, %.1f s, %d threads\n", first, last,
           (unsigned long long)cand, (unsigned long long)surv, (unsigned long long)hits, omp_get_wtime() - t0, omp_get_max_threads());
    return 0;
}
