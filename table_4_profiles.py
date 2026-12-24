"""The profiles F_0, F and E of Table 4 (Theorem D(c)), tested from the definitions at eleven sizes (k, q, n) with
q = ceil(n/k), k >= 4, n >= 3q + 2k - 3 and m = 2k - 1:
  all committees with JR at F_0 contain Y, so Steps 1 to 3 of the proof apply;
  V = X + r is a winner of the lock rule L_q and of the good-set rule G_q at E;
  the largest lock at F contains Y, and no winner of L_q at F contains X, so L_q violates clause (some).

usage: python table_4_profiles.py [control]
  control  at F_0 the ballot {1, v, e_1} is made empty; some committee with JR then misses a member of Y
"""
import sys
from itertools import combinations

SIZES = [(4, 5, 20), (4, 6, 23), (4, 6, 24), (4, 7, 26), (5, 4, 19), (5, 4, 20), (5, 5, 22), (6, 3, 18),
         (6, 4, 21), (7, 3, 20), (7, 3, 21)]


def profiles(k, q, n):
    w = k - 2
    names = [str(h) for h in range(1, w + 1)] + ["r", "v", "y", "z"] + ["e%d" % h for h in range(1, w)]
    bit = {c: 1 << i for i, c in enumerate(names)}

    def ballot(*members):
        return sum(bit[c] for c in members)

    def e(h):
        return "e1" if h == w else "e%d" % h

    X = ballot(*names[:w], "v")
    Y = ballot("v", "y", "z")
    common = [ballot("v")] * (q - 2) + [ballot("y")] * (q - 1) + [ballot("z")] * (q - 1)
    common += [ballot("1", "v"), ballot("1", "v", "e1")] + [ballot("r", "v")] * 2
    for h in range(2, w + 1):
        common += [ballot(str(h), "v", e(h - 1)), ballot(str(h), "v", e(h))]
    common += [0] * (n - (3 * q + 2 * k - 3))
    F0 = common + [bit["y"], bit["z"], X]
    F = common + [Y, Y, X]
    E = common + [Y, Y, 0]
    assert len(F0) == len(F) == len(E) == n and len(names) == 2 * k - 1
    return names, X, X | bit["r"], Y, F0, F, E


def subsets(S):
    T = S
    while True:
        yield T
        if T == 0:
            return
        T = (T - 1) & S


def funded(D, voters, q):
    """Hall's condition: every non-empty part of D has at least q supporters for each of its members."""
    return all(sum(A & part != 0 for A in voters) >= q * part.bit_count() for part in subsets(D) if part)


def nu(voters, q, m):
    able = [1 << c for c in range(m) if sum(A >> c & 1 for A in voters) >= q]
    for size in range(len(able), 0, -1):
        if any(funded(sum(D), voters, q) for D in combinations(able, size)):
            return size
    return 0


def has_JR(W, profile, q, m):
    missing = [A for A in profile if not A & W]
    return all(sum(A >> c & 1 for A in missing) < q for c in range(m))


def committees(m, k):
    return [sum(1 << c for c in W) for W in combinations(range(m), k)]


def largest_lock(profile, k, q, m):
    """Y is a lock if every T that is disjoint from Y with k + 1 - |Y| members is the first set of a pair (T, D).
    Such a D exists if and only if |T| + nu(out(T)) >= k + 1."""
    everything = (1 << m) - 1
    first = {T for T in range(1 << m) if T.bit_count() + nu([A for A in profile if not A & T], q, m) >= k + 1}
    not_first = [[T for T in range(1 << m) if T.bit_count() == size and T not in first] for size in range(k + 2)]
    locks = [L for L in range(everything + 1) if L.bit_count() <= k
             and all(T & L for T in not_first[k + 1 - L.bit_count()])]
    union = 0
    for L in locks:
        union |= L
    assert union in locks
    return union


def wins_good_set_rule(V, profile, q, m):
    """No set P that is funded by voters j with A_j & V inside P has a member outside V."""
    for P in range(1, 1 << m):
        if P & ~V and P.bit_count() * q <= len(profile) \
                and funded(P, [A for A in profile if A & V & ~P == 0], q):
            return False
    return True


control = sys.argv[1:] == ["control"]
holds = 0
for k, q, n in SIZES:
    names, X, V, Y, F0, F, E = profiles(k, q, n)
    m = len(names)
    assert q == -(-n // k) and n >= 3 * q + 2 * k - 3
    if control:
        F0[F0.index(1 | 1 << names.index("v") | 1 << names.index("e1"))] = 0
    winners = [W for W in committees(m, k) if has_JR(W, F0, q, m)]
    missing = sum(Y & ~W != 0 for W in winners)
    line = "(k,q,n) = (%d,%d,%d), m = %d: committees with JR at F_0: %d, not containing Y: %d" % (
        k, q, n, m, len(winners), missing)
    ok = bool(winners) and missing == 0
    if not control:
        lock_E, lock_F = largest_lock(E, k, q, m), largest_lock(F, k, q, m)
        lock_rule = has_JR(V, E, q, m) and lock_E & ~V == 0
        good_set = wins_good_set_rule(V, E, q, m)
        over_X = sum(X & ~W == 0 and lock_F & ~W == 0 and has_JR(W, F, q, m) for W in committees(m, k))
        line += "; V wins at E under L_q: %s, under G_q: %s; largest lock at F contains Y: %s; " \
                "winners of L_q at F that contain X: %d" % (lock_rule, good_set, Y & ~lock_F == 0, over_X)
        ok = ok and lock_rule and good_set and Y & ~lock_F == 0 and over_X == 0
    holds += ok
    print(line, flush=True)
print("RESULT: the claims hold at %d of %d sizes" % (holds, len(SIZES)) + ("" if holds == len(SIZES) else ", FAILS"))
sys.exit(0 if holds == len(SIZES) else 1)
