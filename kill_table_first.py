"""The kill table of Theorem 7.4 with 154 entries (k = 10, s = 3, b = 7): monotonicity, the bound
|kappa(S)| >= |S| - 3 and property (9) for the 63 sets P, tested on all subsets of H = X + Q.

usage: python kill_table_first.py [control]
  control  the value of the entry {1 2 3 4} is replaced by the empty set; the claims must fail
"""
import json
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "data", "kill_table_10.json")) as fh:
    data = json.load(fh)
X, Q, B = data["X"].split(), data["Q"].split(), frozenset(data["B"].split())
H = X + Q
# In the list "y" stands for any one member of Q.
table = {frozenset(S.split()): frozenset(value.split()) for S, value in data["entries"]}
wrong = []


def claim(name, value, expected):
    print("%s: %s" % (name, value))
    if value != expected:
        wrong.append(name)


if sys.argv[1:] == ["control"]:
    print("control: the entry {1 2 3 4} had the value", sorted(table[frozenset("1234")]), "and gets the empty set")
    table[frozenset("1234")] = frozenset()


def kappa(S, l0):
    in_Q = sum(y in S for y in Q)
    if len(S) <= 3:
        return frozenset()
    if len(S) <= 6 and in_Q <= 1:
        return table[frozenset("y" if c in Q else c for c in S)]
    if len(S) == 4 and in_Q == 2:
        return frozenset([l0])
    return B


all_S = [frozenset(S) for r in range(len(H) + 1) for S in combinations(H, r)]
needed = {frozenset("y" if c in Q else c for c in S) for S in all_S
          if 4 <= len(S) <= 6 and sum(y in S for y in Q) <= 1}
claim("entries", len(data["entries"]), 154)
claim("entries are exactly the sets with 4 to 6 members, at most one of them in Q", set(table) == needed, True)
claim("subsets S of H", len(all_S), 1024)
not_monotone = too_small = 0
for l0 in sorted(B):
    value = {S: kappa(S, l0) for S in all_S}
    not_monotone += sum(not value[S] <= value[S | {c}] for S in all_S for c in H if c not in S)
    too_small += sum(len(value[S]) < len(S) - 3 for S in all_S)
claim("failures of monotonicity, all 7 choices of l0", not_monotone, 0)
claim("failures of |kappa(S)| >= |S| - 3, all 7 choices of l0", too_small, 0)

value = {S: kappa(S, "l0") for S in all_S}
reach = {}  # for A with 4 members in X: the big candidates in kappa(S) for some S that property (9) allows
for A in map(frozenset, combinations(X, 4)):
    allowed = [S for S in all_S if 4 <= len(S) <= 6 and sum(y in S for y in Q) <= 1 and len(S - A) <= 2]
    reach[A] = frozenset().union(*(value[S] for S in allowed))
sets_P = [frozenset(P) for r in (1, 2, 3) for P in combinations(sorted(B), r)]
without = [P for P in sets_P if not any(len(value[A]) == 1 and value[A] <= P and B - P - reach[A] for A in reach)]
claim("sets P with 1 to 3 members", len(sets_P), 63)
claim("sets P for which property (9) fails", len(without), 0)
print("RESULT:", "FAILS: " + "; ".join(wrong) if wrong else "all claims hold")
sys.exit(1 if wrong else 0)
