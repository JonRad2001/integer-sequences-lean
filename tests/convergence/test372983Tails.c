/* Finite part of the proof for bounded solutions of OEIS A372983.
   Portable C99. A normal build needs only a C compiler and the C runtime.
   No file access and no input data. */
extern int printf(const char *, ...);

enum { RADIUS = 280, SIDE = RADIUS+1, SAFE = 2000 };
static unsigned char done[SIDE*SIDE*SIDE];
static unsigned long long events, stages;
static int furthest;
typedef struct { int a, b, c; } Triple;

static int abs_i(int a) { return a < 0 ? -a : a; }
static int max_i(int a, int b) { return a > b ? a : b; }
static int norm(Triple d) { return max_i(abs_i(d.a), max_i(abs_i(d.b), abs_i(d.c))); }
static int same(Triple x, Triple y) { return x.a == y.a && x.b == y.b && x.c == y.c; }
static int mod6(int a) { int r = a % 6; return r < 0 ? r+6 : r; }
static int index_of(Triple d) {
    return (((RADIUS+d.a)/2)*SIDE+(RADIUS+d.b)/2)*SIDE+(RADIUS+d.c)/2;
}

/* Return the exact half-step from common sum s to s+1. All times use
   s reduced modulo 12. This subtracts one common multiple of 6 from the
   deadlines, including those used in the test for the opposite fall. */
static int half(Triple *d, int s) {
    if (norm(*d) >= SAFE || (s+d->a)%2 || (s+d->b)%2 || (s+d->c)%2) return 0;
    int x[6] = { (s+d->a)/2, (s-d->c)/2, (s+d->b)/2,
                 (s-d->a)/2, (s+d->c)/2, (s-d->b)/2 };
    int finished = 0, prev = -10000000;
    ++stages;
    for (int iter = 0; iter < 10000; ++iter) {
        ++events;
        int t = 10000000, i = -1;
        for (int j = 0; j < 6; ++j) {
            if (finished & (1 << j)) continue;
            int k = x[j]*x[(j+3)%6] - x[(j+4)%6] - x[(j+5)%6] + 2;
            if (k <= prev) k = prev+1;
            k += mod6(j-k);
            if (k < t) { t = k; i = j; }
        }
        if (i < 0 || t <= prev) return 0;
        prev = t;
        int j = (i+1)%6, k = (i+2)%6, p = (i+3)%6;
        int y1 = x[j], y2 = x[k];
        ++x[i];
        if (!(finished & (1 << j))
                && t-1+x[(i+5)%6]+x[i] >= x[j]*x[(j+3)%6]) ++y1;
        if (!(finished & (1 << k))
                && t+x[i]+y1 >= x[k]*x[(k+3)%6]) ++y2;
        if (t+1+y1+y2 < x[i]*(x[p]-1)) {
            --x[p];
        } else {
            finished |= (1 << i) | (1 << p);
        }
        if (abs_i(x[i]) >= SAFE || abs_i(x[p]) >= SAFE) return 0;
        if (finished == 63) {
            *d = (Triple){x[0]-x[3], x[2]-x[5], x[4]-x[1]};
            furthest = max_i(furthest, norm(*d));
            return 1;
        }
    }
    return 0;
}

static int cycle_step(Triple *d) {
    for (int s = 0; s < 12; ++s) if (!half(d, s)) return 0;
    return 1;
}

static int verify_orbits(void) {
    const Triple periodic[] = {{0,-2,0},{0,0,0},{2,6,2},{4,-2,-2},
                               {0,-2,2},{2,-4,0},{-4,0,2},{4,0,0}};
    const int next[] = {1,2,3,0,5,4,6,7};
    for (int i = 0; i < 8; ++i) {
        Triple d = periodic[i];
        if (!cycle_step(&d) || !same(d, periodic[next[i]])) return 0;
        done[index_of(periodic[i])] = 1;
    }
    return 1;
}

static int verify(Triple first) {
    int path[32], count = 0;
    Triple d = first;
    for (int i = 0; i < 32; ++i) {
        if (d.a%2 || d.b%2 || d.c%2) return 0;
        if (norm(d) <= RADIUS) {
            int id = index_of(d);
            if (done[id]) {
                for (int j = 0; j < count; ++j) done[path[j]] = 1;
                return 1;
            }
            path[count++] = id;
        }
        if (!cycle_step(&d)) return 0;
    }
    return 0;
}

int main(void) {
    if (!verify_orbits()) { printf("Cycle certificate failed.\n"); return 1; }
    int total = 0;
    for (int a = -RADIUS; a <= RADIUS; a += 2)
        for (int b = -RADIUS; b <= RADIUS; b += 2)
            for (int c = -RADIUS; c <= RADIUS; c += 2) {
                if (!verify((Triple){a,b,c})) {
                    printf("Unresolved state %d %d %d.\n", a,b,c);
                    return 2;
                }
                ++total;
            }
    printf("Verified %d starts, %llu half-steps, %llu events. Maximum at a boundary %d.\n",
            total, stages, events, furthest);
    return 0;
}
