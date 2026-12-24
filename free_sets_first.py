"""Free sets at the profile of Table 1 (Proposition 5.8, Tables 2 and 3, Figure 2) and at the profile with 55
voters of Lemma 7.1. Whether a set of candidates is funded is decided by Hall's condition on the types of ballots.

usage: python free_sets_first.py 35 | 55 [control | control-list]
  control       r1 is removed from the only ballot that contains r0 and r1; the claims must fail
  control-list  (55 only) the ballots of the list of excluding voters are shifted by one place; the list must fail
"""
import json
import os
import sys
from collections import Counter
from itertools import combinations

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")


def subsets(s):
    s = sorted(s)
    return (frozenset(t) for r in range(len(s) + 1) for t in combinations(s, r))


def text(s):
    return "{" + " ".join(sorted(s, key=lambda c: (c[0], int(c[1:])))) + "}"


class Profile:
    def __init__(self, types, k, candidates):
        self.types, self.k, self.candidates = Counter(types), k, candidates
        n = sum(self.types.values())
        self.q = -(-n // k)
        self.nu_memo, self.free_memo = {}, {}

    def add(self, ballot, X):
        """One voter with this ballot adds X."""
        types = Counter(self.types)
        types[ballot] -= 1
        types[ballot | X] += 1
        return Profile(+types, self.k, self.candidates)

    def missing(self, S):
        """Types of the ballots that miss S, with their numbers."""
        return [(b, no) for b, no in self.types.items() if not b & S]

    def hall(self, types, D):
        """Is D funded by these voters? Every non-empty part of D needs q supporters for each member."""
        return all(sum(no for b, no in types if b & part) >= self.q * len(part) for part in subsets(D) if part)

    def nu(self, S):
        """Largest size of a set funded by the voters who miss S."""
        if S not in self.nu_memo:
            types = self.missing(S)
            cand = [c for c in self.candidates if sum(no for b, no in types if c in b) >= self.q]
            best = 0
            level = [()]  # funded sets of one size; subsets of funded sets are funded
            while level:
                best = len(level[0])
                level = [D + (c,) for D in level for c in cand if (not D or cand.index(c) > cand.index(D[-1]))
                         and self.hall(types, D + (c,))]
            self.nu_memo[S] = best
        return self.nu_memo[S]

    def free(self, T):
        """No subset S of T, T included, is blocked, that is, has |S| + nu(out(S)) >= k + 1."""
        if T not in self.free_memo:
            self.free_memo[T] = len(T) + self.nu(T) <= self.k and all(self.free(T - {c}) for c in T)
        return self.free_memo[T]

    def in_closure(self, V):
        """Is V a winner of F*, that is, does V contain an inclusion-maximal free set?"""
        return any(self.free(T) and not any(self.free(T | {c}) for c in self.candidates if c not in T)
                   for T in subsets(V))


def main():
    voters, mode = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else ""
    with open(os.path.join(DATA, "profile_%s.json" % voters)) as fh:
        data = json.load(fh)
    X, W = frozenset(data["X"].split()), frozenset(data["W"].split())
    types = {frozenset(b.split()): no for no, b in data["ballots"]}
    if mode == "control":
        ballot = next(b for b in types if {"r0", "r1"} <= b)
        types[ballot - {"r1"}] = types.get(ballot - {"r1"}, 0) + types.pop(ballot)
        print("control:", text(ballot), "becomes", text(ballot - {"r1"}))
    candidates = ["r%d" % h for h in range(13)] + ["x1", "x2", "y0", "y1"]
    before = Profile(types, data["k"], candidates)
    after = before.add(frozenset(), X)
    wrong = []

    def claim(name, value, expected):
        print("%s: %s" % (name, value))
        if value != expected:
            wrong.append(name)

    claim("voters", sum(types.values()), int(voters))
    print("k %d, q %d, candidates %d, types of ballots %d" % (before.k, before.q, len(candidates), len(types)))
    print("supporters:", " ".join("%s:%d" % (c, sum(no for b, no in types.items() if c in b)) for c in candidates))
    claim("before the change, W = %s is free" % text(W), before.free(W), True)

    if voters == "35":
        columns = [frozenset(r0 + y) for r0 in ((), ("r0",)) for y in ((), ("y0",), ("y1",), ("y0", "y1"))]
        good = sum(before.nu(frozenset(row["S_in_x1_x2"].split()) | col) == value
                   for row in data["table_2"] for col, value in zip(columns, row["values"]))
        claim("Table 2, values that agree (of 32)", good, 32)
        rows = [(frozenset(S.split()), frozenset(D.split())) for S, D in data["table_3"]]
        good = sum(len(S) + len(D) == 6 and after.hall(after.missing(S), D) for S, D in rows)
        claim("Table 3, sets that are funded as listed, sizes adding up to 6 (of 16)", good, 16)
        pairs = {frozenset(e.split("-")) for e in data["figure_2_edges"].split()}
        joined = {frozenset(p) for p in combinations(candidates[:13], 2) if any(set(p) <= b for b in types)}
        claim("Figure 2, edges", len(pairs), 29)
        claim("Figure 2, edges are the pairs with a common supporter", pairs == joined, True)
        claim("voters who approve r0 and r1", sum(no for b, no in types.items() if {"r0", "r1"} <= b), 1)
        for c in candidates[13:]:
            print("%s kills" % c, text({r for r in candidates[:13] if any({c, r} <= b for b in types)}))

    committees = [X | frozenset(p) for p in combinations([c for c in candidates if c not in X], 2)]
    claim("committees that contain X", len(committees), 91)
    if voters == "35":
        claim("committees that contain X and none of the 16 sets of Table 3",
              sum(not any(S <= V for S, _ in rows) for V in committees), 0)
    claim("free committees that contain X after the change", sum(after.free(V) for V in committees), 0)
    closure = [V for V in committees if after.in_closure(V)]
    claim("of the committees that contain X, in F* after the change", len(closure), 46)

    disjoint = meeting = 0
    for V in closure:
        excluding = [b for b in after.types if not V <= b and not after.add(b, V).in_closure(V)]
        disjoint += any(not b & V for b in excluding)
        meeting += bool(excluding) and all(b & V for b in excluding)
    claim("of these, excluded by a voter with a ballot disjoint from V", disjoint, 40 if voters == "35" else 46)
    claim("of these, excluded only by voters whose ballots meet V", meeting, 6 if voters == "35" else 0)

    if voters == "55":
        with open(os.path.join(DATA, "excluding_voters_55.json")) as fh:
            listed = [(frozenset(V.split()), frozenset(b.split())) for V, b in json.load(fh)]
        if mode == "control-list":
            print("control: the ballots of the list are shifted by one place")
            listed = [(V, listed[i - 1][1]) for i, (V, _) in enumerate(listed)]
        claim("the list names exactly the committees in F*", sorted(map(sorted, (V for V, _ in listed)))
              == sorted(map(sorted, closure)), True)
        good = sum(b in after.types and not b & V and not after.add(b, V).in_closure(V) for V, b in listed)
        claim("list of excluding voters, lines that hold (of 46)", good, 46)

    print("RESULT:", "FAILS: " + "; ".join(wrong) if wrong else "all claims hold")
    sys.exit(1 if wrong else 0)


main()
