/*
 * Test translation of calls to declration
 *
 * This test will be ran without --translate-all-helpers, meaning we have to
 * manually mark them for translation.
 */

#define ANNOTATE(str) __attribute__((annotate("helper-to-tcg")))

int fdecl0(int a);

ANNOTATE("helper-to-tcg")
int f0(int cond, int b) {
    if (cond) {
        return fdecl0(b);
    }
    return 0;
}

ANNOTATE("immediate: 1")
int fdecl1(int a);

ANNOTATE("helper-to-tcg")
ANNOTATE("immediate: 1")
int f1(int cond, int b) {
    if (cond) {
        return fdecl1(b);
    }
    return 0;
}

ANNOTATE("returns-immediate")
ANNOTATE("immediate: 1")
int fdecl2(int a);

ANNOTATE("helper-to-tcg")
ANNOTATE("immediate: 1")
int f2(int cond, int b) {
    if (cond) {
        return b + fdecl2(b);
    }
    return 0;
}
