"""Proposition 8.1 by groups: for every committee all 255 non-empty groups of voters and all numbers l are tried, and
the definitions of Section 8.1 are evaluated word by word. Voters and candidates are bits of integers.

usage: python all_committees_second.py [control]
  control  voter 1 of the first pair adds only b, and voter 7 of the second pair adds only a; no violation may be found
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
control = sys.argv[1:] == ["control"]


def mask(letters):
    return sum(1 << "abcdef".index(c) for c in letters)


def letters(S):
    return "".join(c for i, c in enumerate("abcdef") if S >> i & 1)


def properties(ballots, W, k):
    """Names of the properties that the committee W has."""
    n, good = len(ballots), {"JR": True, "PJR": True, "EJR": True, "PJR+": True, "EJR+": True}
    for G in range(1, 1 << n):
        group = [ballots[v] for v in range(n) if G >> v & 1]
        common, union, most = 63, 0, 0
        for A in group:
            common &= A
            union |= A
            most = max(most, (A & W).bit_count())
        for l in range(1, k + 1):
            if k * len(group) < l * n:
                continue
            if common.bit_count() >= l:  # an l-cohesive group
                good["PJR"] &= (union & W).bit_count() >= l
                good["EJR"] &= most >= l
                if l == 1:
                    good["JR"] &= union & W != 0
            if common & ~W:  # all members support a candidate outside W
                good["PJR+"] &= (union & W).bit_count() >= l
                good["EJR+"] &= most >= l
    return {p for p in good if good[p]}


with open(os.path.join(HERE, "data", "profiles_k4_n8.json")) as fh:
    cases = json.load(fh)
violated = []
for case in cases:
    k, X, j = case["k"], mask(case["X"]), case["voter"] - 1
    if control:
        X = mask(case["X"][0])
        print("control: only", letters(X), "is added")
    old = [mask(b) for b in case["ballots"]]
    new = old[:j] + [old[j] | X] + old[j + 1:]
    committees = [W for W in range(64) if W.bit_count() == k]
    table_old = {W: properties(old, W, k) for W in committees}
    table_new = {W: properties(new, W, k) for W in committees}
    print("ballots", " ".join(letters(b) for b in old), "->", " ".join(letters(b) for b in new) + ";",
          len(committees), "committees")
    for p in case["properties"]:
        winners_old = [W for W in committees if p in table_old[W]]
        lost = [W for W in committees if p in table_new[W] and X & ~W]
        fails = bool(winners_old) and all(X & ~W == 0 for W in winners_old) and bool(lost)
        violated += [p] if fails else []
        print("  %-4s before: %s; after, without all of X: %s; clause (all) violated: %s" % (
            p, " ".join(map(letters, winners_old)), " ".join(map(letters, lost)) or "none", fails))
print("RESULT:", "clause (all) is violated by all 5 rules" if len(violated) == 5
      else "FAILS for %d of 5 rules" % (5 - len(violated)))
sys.exit(0 if len(violated) == 5 else 1)
