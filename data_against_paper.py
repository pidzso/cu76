"""Compares the profiles and tables in the folder data with the tables printed in cu76.tex: Table 1, Table 2, Table 3,
Figure 2, the profile with 55 voters of Section 7.1 and the two profiles of Proposition 8.1.

usage: python data_against_paper.py [control]
  control  one voter is moved from the first to the second ballot of both profiles; the comparison must fail
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "cu76.tex"), encoding="utf8") as fh:
    tex = fh.read()


def load(name):
    with open(os.path.join(HERE, "data", name)) as fh:
        return json.load(fh)


def members(s):
    return frozenset(a + (b or c) for a, b, c in re.findall(r"([rxy])_(?:\{(\d+)\}|(\d))", s))


def printed_ballots(columns):
    start = tex.index("&".join(["no.&ballot"] * columns) + r"\\")
    body = tex[start:].split(r"\hline")[1]
    return {members(b): int(no) for no, b in re.findall(r"(\d+)&\$(\\emptyset|[rxy_{}\d]+)\$", body)}


profile_35, profile_55 = load("profile_35.json"), load("profile_55.json")
if sys.argv[1:] == ["control"]:
    print("control: one voter is moved in both profiles")
    for p in (profile_35, profile_55):
        p["ballots"][0][0] -= 1
        p["ballots"][1][0] += 1
checks = []
for name, p, columns in (("Table 1", profile_35, 4), ("the profile with 55 voters", profile_55, 5)):
    printed = printed_ballots(columns)
    print("%s: %d types of ballots, %d voters printed" % (name, len(printed), sum(printed.values())))
    checks.append((name, printed == {frozenset(b.split()): no for no, b in p["ballots"]}))
table_2 = tex[tex.index(r"$S\cap\{x_1,x_2\}$&"):]
rows = re.findall(r"\$(\\emptyset|x_1x_2|x_1|x_2)\$((?:&\d){8})\\\\", table_2)[:4]
checks.append(("Table 2", {members(a): [int(v) for v in b[1:].split("&")] for a, b in rows}
               == {frozenset(r["S_in_x1_x2"].split()): r["values"] for r in profile_35["table_2"]}))
table_3 = tex[tex.index("$S$&funded&$S$&funded"):].split(r"\hline")[1]
checks.append(("Table 3", {(members(a), members(b)) for a, b in re.findall(r"\$([^$]+)\$&\$([^$]+)\$", table_3)}
               == {(frozenset(a.split()), frozenset(b.split())) for a, b in profile_35["table_3"]}))
edges = re.search(r"\\foreach \\a/\\b in \{([^}]*)\}", tex).group(1).split(",")
checks.append(("Figure 2", {frozenset(e.split("/")) for e in edges}
               == {frozenset(e.split("-")) for e in profile_35["figure_2_edges"].split()}))
first, second = load("profiles_k4_n8.json")
flat = " ".join(tex.split())
for name, sentence, case in (("Proposition 8.1, first pair", "Let the ballots of $E$ be ", first),
                             ("Proposition 8.1, second pair", "For EJR+ take the ballots ", second)):
    text = flat[flat.index(sentence) + len(sentence):][:120]
    checks.append((name, re.findall(r"\$([a-f]+)\$", text)[:8] == case["ballots"]))
for name, same in checks:
    print("%s: %s" % (name, "equal" if same else "DIFFERENT"))
bad = sum(not same for _, same in checks)
print("RESULT:", "FAILS: %d of %d comparisons" % (bad, len(checks)) if bad
      else "all %d comparisons hold" % len(checks))
sys.exit(1 if bad else 0)
