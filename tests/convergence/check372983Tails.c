/* Independent direct-recurrence spot tests can pipe signed states to this helper. */
#define main verify_finite_set
#include "test372983Tails.c"
#undef main
extern int scanf(const char *, ...);

int main(void) {
    Triple d;
    int s;
    while (scanf("%d%d%d%d", &s, &d.a, &d.b, &d.c) == 4) {
        if (s < 0 || s >= 12 || !half(&d, s)) return 3;
        printf("%d %d %d\n",d.a,d.b,d.c);
    }
    return 0;
}
