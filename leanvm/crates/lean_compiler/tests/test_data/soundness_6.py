from snark_lib import *


# An `assert a == b` where `a` is computed just before and nothing else reads `b`. The
# optimizer fused it into the assignment `b = ...`, which the compiler then took for the
# definition of `b` and dropped as a dead store: the assert was gone.
def main():
    p = 0
    equals_sum(p[0], p[1], p[2])
    products_agree(p[0], p[1], p[3], p[4])
    equals_both(p[5], p[6], p[7])
    return


def equals_sum(a, b, expected):
    # one side is a parameter that only the assert reads
    assert a + b == expected
    return


def products_agree(a, b, c, d):
    # both sides are computed
    assert a * b == c * d
    return


def equals_both(a, b, expected):
    # two asserts, and nothing else, read `expected`
    assert a + b == expected
    assert a * b == expected
    return
