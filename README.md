# Supplementary programs for "Justified representation with support monotonicity for small committees, few voters or few losing candidates"

This folder holds the data, the programs and the Lean files of the paper `cu76.tex`, `cu76.pdf`. The paper asks for rules that elect k of m candidates from approval ballots of n voters, with ties, and that have justified representation (JR) and satisfy support monotonicity without additional voters: clauses (all) and (some) for every added set (the overlapping axiom) or for added sets that are disjoint from the old ballot (the disjoint axiom). The good-set rule G_q satisfies the overlapping axiom for n <= 2k + 4 and for (k,n) = (6,19), and Theorem A gives its exact range; the lock rule L_q satisfies clause (all) at all sizes and both clauses for m <= k + 2 (Theorem B); the persistence rule P satisfies both for k <= 5 (Theorem C). Limits: no rule between the free-set rule F and its extension F* satisfies clause (some) for k >= 5 (Theorem D(a)), none between F and F+ for k >= 27 (Theorem D(b)), at some profiles a set inside a winner of L_q and of G_q cannot be elected by any rule with JR and both clauses (Theorem D(c)), F satisfies clause (some) for all m and n exactly if k <= 4 (Theorem 5.5, with Proposition 5.8 for k = 5), and P violates it for k >= 10 (Theorem 7.4). For the disjoint axiom the purchase rule M_p works at all sizes and has PJR+ for p = n/k (Theorem E), an ABC scoring rule with JR works for all n exactly if k <= 3 or m = k + 1 (Theorem F), and the rules that elect all committees with JR, PJR, EJR, PJR+ or EJR+ violate clause (all) (Proposition 8.1). Computations enter the proofs of Theorem D(a) (through Lemma 7.1), Theorem 7.4 and Proposition 8.1(b); everything else is proved by hand, and for Proposition 5.8 and Theorem D(b) and (c) the programs below repeat parts of the proof. Statement, table and section numbers refer to the compiled paper.

**Requirements.** Python 3.10 or later and Go 1.27, standard libraries only; the programs were run with Python 3.14.11 and Go 1.27.5 on a Windows laptop, with at most 2 threads (`GOMAXPROCS=2`) at low priority. Run every command from this folder. Build the three Go programs first: `go build -C free_sets_second`, `go build -C kill_table_second`, `go build -C kill_table_27`. `kill_table_27` needs 640 MiB of memory for its two arrays. Each program compares what it computes with the values of the paper and ends with a line `RESULT:`; only `lean/gen/check_profiles.py` prints its five lines without such a line. A pass is the text in the column Expected output. Rows marked "must fail" are controls: the program gets spoiled data or a spoiled construction, and the pass is that its `RESULT:` line contains `FAILS`. The exit code is 0 if all claims hold and 1 if one fails, so the controls end with exit code 1. The Lean files are checked as described in `lean/README.md`.

**Two programs for one statement.** `free_sets_first.py` and `free_sets_second` share no code: the first decides whether a set of candidates is funded by Hall's condition on the types of ballots, the second by maximum matchings on single voters. `kill_table_first.py` and `kill_table_second` share no code: the first tests the properties of the table with sets, the second tests them with bit masks and then works on the 6800 ballots. `all_committees_first.py` and `all_committees_second.py` share only the lines that read the data file and the form of the printed lines: the first counts, for each number l, the voters who can belong to a violating group, the second goes through all 255 groups of voters.

## Theorem D(a): Lemma 7.1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 7.1 | the profile with 55 voters: X + {y0, y1} is a winner of F; after voter i has added X, 46 of the 91 committees that contain X are in F*; for each of them some voter whose ballot is disjoint from V excludes V; every line of `data/excluding_voters_55.json` | `python free_sets_first.py 55` | `is free: True`; `committees that contain X: 91`; `in F* after the change: 46`; `ballot disjoint from V: 46`; `lines that hold (of 46): 46`; `RESULT: all claims hold` | 48 s |
| Lemma 7.1 | the same with the second program | `free_sets_second/free_sets_second 55` | the same numbers; `RESULT: all claims hold` | 9 s |
| Lemma 7.1, control, must fail | r1 is removed from the only ballot that contains r0 and r1 | `python free_sets_first.py 55 control` | `free committees that contain X after the change: 1`; `RESULT: FAILS` | 24 s |
| Lemma 7.1, control, must fail | the list of excluding voters is shifted by one place | `python free_sets_first.py 55 control-list` | `lines that hold (of 46): 24`; `RESULT: FAILS` | 43 s |
| Lemma 7.1, control, must fail | r0 is removed from one ballot | `free_sets_second/free_sets_second 55 control` | `W = {r0 x1 x2 y0 y1} is free: false`; `RESULT: FAILS` | 5 s |
| Lemma 7.1, control, must fail | every line of the list gets the last ballot of the list | `free_sets_second/free_sets_second 55 control-list` | `lines that hold (of 46): 24`; `RESULT: FAILS` | 10 s |

## Proposition 5.8, Tables 1 to 3 and Figure 2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 5.8, Table 2, Table 3, Figure 2; the paragraph after the proof of Theorem D(a) | the profile with 35 voters: numbers of supporters; W is free; the 32 values of Table 2; the 16 blocked sets of Table 3 and that they meet all 91 committees; the 29 edges; no committee that contains X is free after the change; 46 of the 91 are in F*, each excluded by a voter, 6 of them only by voters whose ballots meet V | `python free_sets_first.py 35` | `(of 32): 32`; `(of 16): 16`; `Figure 2, edges: 29`; `free committees that contain X after the change: 0`; `in F* after the change: 46`; `disjoint from V: 40`; `ballots meet V: 6`; `RESULT: all claims hold` | 29 s |
| the same | the same with the second program | `free_sets_second/free_sets_second 35` | the same numbers; `RESULT: all claims hold` | 3 s |
| the same, control, must fail | r1 is removed from the only ballot that contains r0 and r1 | `python free_sets_first.py 35 control` | `(of 16): 15`; `free committees that contain X after the change: 1`; `RESULT: FAILS` | 14 s |
| the same, control, must fail | r0 is removed from one ballot | `free_sets_second/free_sets_second 35 control` | `(of 32): 20`; `(of 16): 14`; `RESULT: FAILS` | 2 s |

## Theorem 7.4

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem 7.4, the table with 154 entries | over all 1024 subsets S of H: the table is monotone, \|kappa(S)\| >= \|S\| - 3; property (9) holds for the 63 sets P | `python kill_table_first.py` | `entries: 154`; three lines with `0` failures; `sets P with 1 to 3 members: 63`; `RESULT: all claims hold` | under 1 s |
| Theorem 7.4, the table and the ballots for k = 10 | the same properties; then on the ballots with q = 680 and n = 6800: the conditions on q, H is a winner of F at E_0, and for each of the 120 committees V that contain X a label Y inside V that is blocked, so that all steps of the second group are legal, and I(G) is not inside V | `kill_table_second/kill_table_second` | `voters: 6800`; `q 680, rho 687`; `committees V that contain X: 120`; `I(G) not inside V: 120`; `RESULT: all claims hold` | 22 s |
| the same, control, must fail | the entry of {1, 2, 3, 4} is replaced by the empty set | `python kill_table_first.py control` | `property (9) fails: 9`; `RESULT: FAILS` | under 1 s |
| the same, control, must fail | the same change of the table | `kill_table_second/kill_table_second control-entry` | `property (9) fails: 9`; `H is a winner of F at E_0: false`; `RESULT: FAILS` | 22 s |
| the same, control, must fail | one voter adds the label Y instead of a group | `kill_table_second/kill_table_second control-group` | `I(G) not inside V: 0`; `RESULT: FAILS` | 24 s |

## Proposition 8.1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 8.1(a) and (b) | k = 4, m = 6, n = 8: all 15 committees, before and after the change; first pair of profiles for JR, PJR, EJR and PJR+, second pair for EJR+ | `python all_committees_first.py` | `bdef` appears in four lines, `adef` in one; `RESULT: clause (all) is violated by all 5 rules` | under 1 s |
| the same | the same with the second program | `python all_committees_second.py` | the same committees; `RESULT: clause (all) is violated by all 5 rules` | under 1 s |
| the same, control, must fail | the two pairs of profiles are exchanged | `python all_committees_first.py control` | `RESULT: FAILS for 5 of 5 rules` | under 1 s |
| the same, control, must fail | only one candidate is added | `python all_committees_second.py control` | `RESULT: FAILS for 5 of 5 rules` | under 1 s |
| the same | the check that belongs to the Lean file | `python lean/gen/check_profiles.py` | five lines, four that end in `['bdef']` and one that ends in `['adef']` | under 1 s |

## Theorem D(b) and (c)

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem D(b), k = 27 | the sets D_a meet in 4 elements; over all 2^27 sets of small candidates: the table is monotone, \|kappa(S)\| >= \|S\| - 8; the claims on I(E_2) in both cases, for all 19 values of a and of x_0, as they follow from the table by Lemma 7.2(b) and (c); no set S of small candidates is left for a committee V_2. The ballots of E_2 are not built, and Lemma 7.2 is used as proved by hand | `kill_table_27/kill_table_27` | `sets S tested: 134217728`; 38 lines that contain `inside the claimed set: true` and end in `V_2: 0`; `RESULT: all claims hold` | 78 s |
| Theorem D(b), control, must fail | rule (IV) of the table is left out | `kill_table_27/kill_table_27 control-IV` | `V_2: 19` in the case that P is empty; `RESULT: FAILS` | 6 s |
| Theorem D(b), control, must fail | five groups add Y instead of six | `kill_table_27/kill_table_27 control-groups` | `inside the claimed set: false`; `RESULT: FAILS` | 6 s |
| Theorem D(c), Table 4 | at eleven sizes (k,q,n), from (4,5,20) to (7,3,21): all committees with JR at F_0 contain Y; V wins at E under L_q and G_q; the largest lock at F contains Y; no winner of L_q at F contains X | `python table_4_profiles.py` | `RESULT: the claims hold at 11 of 11 sizes` | under 1 s |
| Theorem D(c), control, must fail | the ballot {1, v, e_1} is made empty at F_0 | `python table_4_profiles.py control` | `RESULT: the claims hold at 0 of 11 sizes, FAILS` | under 1 s |

## The data and the printed tables

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Tables 1 to 3, Figure 2, the profile of Lemma 7.1, the ballots of Proposition 8.1 | the files in `data` agree with `cu76.tex` | `python data_against_paper.py` | `RESULT: all 7 comparisons hold` | under 1 s |
| the same, control, must fail | one voter is moved to another ballot in both profiles | `python data_against_paper.py control` | `RESULT: FAILS: 2 of 7 comparisons` | under 1 s |

## Folders and files

- `cu76.tex`, `cu76.pdf`: the paper.
- `data/profile_55.json`: the profile of Lemma 7.1. `data/profile_35.json`: Table 1, with Table 2, Table 3 and the edges of Figure 2. In both, `ballots` holds pairs of a number of voters and a ballot, and voter i is the one with the empty ballot.
- `data/excluding_voters_55.json`: one line for each of the 46 committees V of Lemma 7.1, with V and the ballot of a voter j that excludes it.
- `data/kill_table_10.json`: the table of Theorem 7.4, one line for each of the 154 entries, with S and kappa(S). The letter y in S stands for any one member of Q, and l0 is the candidate l_0 of the proof.
- `data/profiles_k4_n8.json`: the two pairs of profiles of Proposition 8.1, each given by the old profile, the voter and the added set X.
- `free_sets_second`, `kill_table_second`, `kill_table_27`: Go programs, one folder each with `main.go` and `go.mod`.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 9, five files that import Mathlib only: `RuleV.lean` (Theorem A(a) and (b) and its last statement; the good-set rule G_q is called `ruleV`), `LockRule.lean` (Lemma 4.3 and Theorem B; the lock rule L_q is called `ruleJ`), `NoRule.lean` (Theorem D(c), with the winner of L_q and of G_q), `AllCommittees.lean` (Proposition 8.1(a) and (b) and its last statement, without the existence of a committee with EJR+) and `FreeSets.lean` (Lemmas 5.1 to 5.3 and Theorem 5.4; the rules F, F* and F+ are called `ruleF`, `ruleFstar` and `ruleFplus`). `lean/README.md` states what each theorem says, what is not formalized, the versions, and how to check the files; `lean/gen` holds the parts from which the five files are put together, the check of the two small profiles and the mutation tests.

## Exact arithmetic

All programs compute with integers and finite sets only; no floating-point number occurs in them.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
