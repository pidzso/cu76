"""Proposition 8.1: the rules "all committees with JR (PJR, EJR, PJR+, EJR+)" violate clause (all) at k = 4, m = 6,
n = 8. The 15 committees are tested before and after the change. A property is tested by counting, for each number l
and each possible witness, the voters who can belong to a violating group; no groups are listed.

usage: python all_committees_first.py [control]
  control  the two pairs of profiles are exchanged; no violation is found for EJR+ on the first pair
"""
import json
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "data", "profiles_k4_n8.json")) as fh:
    cases = json.load(fh)
if sys.argv[1:] == ["control"]:
    print("control: the profiles are exchanged")
    cases[0]["properties"], cases[1]["properties"] = cases[1]["properties"], cases[0]["properties"]


def has(prop, ballots, W, k, C):
    n = len(ballots)
    for l in range(1, k + 1):
        if prop == "JR" and l > 1:
            break
        # common candidates of the violating group: l of any kind, or one outside W for the properties with +
        common = [{c} for c in C - W] if prop.endswith("+") else map(set, combinations(sorted(C), l))
        for T in common:
            group = [A & W for A in ballots if T <= A]
            if prop in ("EJR", "EJR+", "JR"):
                largest = sum(len(A) < l for A in group)
            else:  # PJR, PJR+: the members of W approved in the group lie in a set D with l - 1 members
                largest = max(sum(A <= set(D) for A in group) for D in combinations(sorted(W), l - 1))
            if k * largest >= l * n:
                return False
    return True


fails = 0
for case in cases:
    k, C, X = case["k"], set(case["candidates"].split()), set(case["X"])
    before = [set(b) for b in case["ballots"]]
    after = [set(b) for b in before]
    after[case["voter"] - 1] |= X
    assert not before[case["voter"] - 1] & X and len(before) == 8
    committees = [set(W) for W in combinations(sorted(C), k)]
    print("ballots", " ".join(case["ballots"]) + "; voter", case["voter"], "adds", case["X"] + ";",
          len(committees), "committees")
    for prop in case["properties"]:
        old = [W for W in committees if has(prop, before, W, k, C)]
        new = [W for W in committees if has(prop, after, W, k, C)]
        without = ["".join(sorted(W)) for W in new if not X <= W]
        violated = bool(old) and all(X <= W for W in old) and bool(without)
        fails += not violated
        print("  %-4s before: %s; after: %d, of these without all of X: %s; clause (all) violated: %s" % (
            prop, " ".join("".join(sorted(W)) for W in old), len(new), " ".join(without) or "none", violated))
print("RESULT:", "FAILS for %d of 5 rules" % fails if fails else "clause (all) is violated by all 5 rules")
sys.exit(1 if fails else 0)
