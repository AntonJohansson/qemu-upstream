/*
 * Test translation of dependent functions.
 *
 * This test will be ran without --translate-all-helpers, meaning we have to
 * manually mark them for translation.
 */

#define ANNOTATE(str) __attribute__((annotate("helper-to-tcg")))

/*
 * Only the inner0 is marked for translation, outer0 will be skipped.
 */
ANNOTATE("helper-to-tcg")
int inner0(int a) {
    return a + 5;
}

int outer0(int cond, int b) {
    if (cond) {
        return inner0(b);
    }
    return 0;
}

/*
 * Both inner1 and outer1 will be translated since outer1 is marked for
 * translation and depends on inner1.
 */
int inner1(int a) { return a + 5; }

ANNOTATE("helper-to-tcg")
int outer1(int cond, int b) {
    if (cond) {
        return inner1(b);
    }
    return 0;
}

/*
 * Both `inner2` and `outer2` will fail tranlsation and not be emitted as
 * `inner2` is malformed.
 */

int external2(int);

int inner2(int a) {
    /*
     * `inner2` will fail to translate as `external` is not defined and
     * `--allow-decl-call` is not set.
     */
    return external2(a);
}

ANNOTATE("helper-to-tcg")
int outer2(int cond, int a) {
    if (cond) {
        return inner2(a);
    }
    return 0;
}

/*
 * Both `inner2` and `outer2` will fail tranlsation and not be emitted as
 * `inner2` is malformed.
 */

int external3(int);

int helper_inner3(int a) {
    /*
     * `inner2` will fail to translate as `external` is not defined and
     * `--allow-decl-call` is not set.
     */
    return external3(a);
}

ANNOTATE("helper-to-tcg")
int outer3(int cond, int a) {
    if (cond) {
        return helper_inner3(a);
    }
    return 0;
}
