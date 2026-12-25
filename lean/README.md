# CU76: Lean files

Approval-based committee rules with justified representation (JR) and support monotonicity: the rule J (the lock rule of the paper: the committees with JR that contain the largest lock), the rule v (the good-set rule of the paper), a set that no rule with JR and both clauses elects, the free-set rule F with the rules between F and F+ (Theorem 5.4), and the failure of the rules "all committees with JR, PJR, EJR, PJR+, EJR+". The column Paper gives the statement of the paper.

No theorem has a hypothesis that stands for an unproved step. The hypotheses are only the size conditions shown in the tables.

## Files

- `LockRule.lean`: pairs, locks, the rule J, and the clause "some" for at most `k + 2` candidates.
- `RuleV.lean`: the rule v, both clauses, and the existence theorem for `n <= 2k + 4`.
- `NoRule.lean`: the family of profiles for `k >= 4`, the failure of the clause "some" for the rule J, and the winner of the rule J and of the rule v that contains the set.
- `AllCommittees.lean`: the two profiles with 6 candidates, 4 seats and 8 voters, and the two positive statements on the rule "all committees with EJR+".
- `FreeSets.lean`: blocked and free sets, the rules F, F* and F+, and Theorem 5.4.
- `gen/*.body.lean`, `gen/prelude.lean`: the parts, all written by hand. `gen/build.sh` puts the five files together from them, so that common definitions and lemmas are the same text in every file.
- `gen/check_profiles.py`: checks the two profiles of `AllCommittees.lean` from the definitions, in exact integers, without Lean.
- `gen/mutate.py`: the mutation tests.

Each of the five files imports Mathlib only and compiles on its own.

## The definitions

- "Election": a finite type `V` of voters, a finite type `C` of candidates, a profile `A : V -> Finset C`. Ballots may be empty. `n = Fintype.card V`, `m = Fintype.card C`. All theorems of `LockRule`, `RuleV`, `NoRule` and `FreeSets`, and the two positive statements on EJR+ in `AllCommittees`, hold for arbitrary finite types, so for `Fin n` and `Fin m`.
- "Rule": `Rule V C`, a function from profiles to sets of committees. `IsRule k f`: at every profile the output is not empty and every winner has `k` members. `V` and `C` are fixed; a statement "for all m and n" is the statement for all types `V` and `C`.
- "Voter i adds X": `addTo A i X`, the ballot of `i` becomes the union of `A i` and `X`. `X` may meet the old ballot.
- "Clause all" and "clause some": `ClauseAll f`, `ClauseSome f`, for every profile, voter and set `X`. The overlapping axiom is both together. `ClauseAllDisjoint k f` is the clause "all" only for non-empty `X` with at most `k` members that are disjoint from the ballot; it follows from `ClauseAll` (`ClauseAll.disjoint`).
- "JR for groups of q voters": `JR q A W`, no candidate has `q` supporters who approve nothing in `W`. For `q = ceil(n/k)` this is the usual definition with groups of at least `n/k` voters (`jr_iff_usual`). `HasJR q f`: every winner has it.
- "D is funded by U": `Funded A q U D`, an assignment of voters to candidates (each voter to at most one) that gives every member of `D` at least `q` voters of `U` who approve it. This is the same as pairwise disjoint groups of exactly `q` supporters in `U`, one group for each member of `D` (`funded_iff_groups`).
- "Pair (S,D)": `IsPair k q A S D`, disjoint sets with `|S| + |D| >= k + 1`, `D` funded by the voters who approve nothing in `S`.
- "Lock": `JLock k q A Y`, `|Y| <= k` and every `T` disjoint from `Y` with `|T| = k + 1 - |Y|` is the first set of a pair. `largestLock k q A` is the union of all locks.
- "Rule J": `ruleJ k q`, the committees with `k` members that have JR for groups of `q` voters and contain `largestLock k q A`.
- "V-good": `Good q A W P`, `P` is not empty and is funded by the voters whose ballots meet `W` only inside `P`. "Rule v": `ruleV k q`, the committees `W` with `k` members such that every `W`-good set is inside `W`.
- PJR, EJR, PJR+, EJR+ (`AllCommittees.lean`): for every `l` from 1 to `k` and every group `G` of voters with `l n <= k |G|`, as in the comments of the file. `allWith k P` is the rule "all committees with `k` members and the property `P`". `ViolatesAllDisjoint k f`: there are a profile, a voter and a non-empty set `X` with at most `k` members, disjoint from the ballot, such that `f` has a winner at the profile, all its winners contain `X`, and after the voter has added `X` some winner does not contain `X`.
- "Blocked", "free" (`FreeSets.lean`): `Blocked k q A S`, some set `D` that is funded by the voters who approve nothing in `S` has `|S| + |D| >= k + 1`; this is `|S| + nu(out(S)) >= k + 1`. `Free k q A T`: no subset of `T` is blocked. `ruleF k q`: the free sets with `k` members. `ruleFstar k q`: the committees that contain an inclusion-maximal free set. `ruleFplus k q`: the committees with JR for groups of `q` voters that contain every candidate that is in all winners of `ruleF k q`. The paper uses `q = ceil(n/k)` here; the theorems hold for every `q` with `n < q (k + 1)`.

## Theorems

### LockRule.lean

Here `n < q (k + 1)` is the condition `Fintype.card V < q * (k + 1)`.

| Lean name | Paper | Meaning |
|---|---|---|
| `jr_iff_usual` | definition of JR | `JR` with `q = ceil(n/k)` is the usual definition |
| `funded_iff_groups` | definition of funding | the assignment form and the form with disjoint groups agree |
| `lock_union` | Lemma 4.3 | for `n < q (k + 1)` the union of two locks is a lock |
| `largest_lock` | Lemma 4.3 | so `largestLock` is a lock and contains every lock |
| `ruleJ_nonempty` | Theorem B(a) | for `n < q (k + 1)`, `m >= k + 1`: the rule J has a winner at every profile, all winners have `k` members |
| `ruleJ_JR` | Theorem B(a) | every winner of the rule J has JR for groups of `q` voters |
| `ruleJ_clauseAll` | Theorem B(a) | for `n < q (k + 1)`: the rule J satisfies the clause "all" for every `X` |
| `ruleJ_inter` | Theorem B(a) | for `n < q (k + 1)`: a candidate is in every winner of the rule J if and only if it is in the largest lock |
| `ruleJ_anonymous`, `ruleJ_neutral` | Theorem B(a) | permuting the voters keeps the winners; renaming the candidates renames them |
| `ruleJ_one_loser` | Theorem B(b) | for `m = k + 1`, `n < q (k + 1)`: the rule J satisfies the clause "some" |
| `ruleJ_two_losers` | Theorem B(b) | for `m = k + 2`, `q >= 1`, `n <= q k`: the rule J satisfies the clause "some" |
| `exists_rule_two_losers` | Theorem B(b) | for `k >= 1`, `n >= 1`, `k + 1 <= m <= k + 2` there is a rule with JR (`q = ceil(n/k)`) and both clauses |

### RuleV.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `ruleV_nonempty` | Theorem A(a) | for `n < q (k + 1)`, `m >= k + 1`: the rule v has a winner at every profile, all winners have `k` members |
| `ruleV_JR` | Theorem A(a) | for `q >= 1` every winner of the rule v has JR for groups of `q` voters |
| `ruleV_clauseSome` | Theorem A(a) | for `n < q (k + 1)`: the rule v satisfies the clause "some" for every `X` |
| `ruleV_anonymous`, `ruleV_neutral` | Theorem A(a) | anonymity and neutrality |
| `ruleV_shrinks` | Theorem A(b) | for `n < q (k + 1)` and (`q <= 2` or `n + 5 <= 2k + 3q`): if `X` is inside every winner, then every winner after one voter adds `X` was a winner before |
| `ruleV_clauseAll` | Theorem A(b) | under the same conditions: the clause "all" for every `X` |
| `exists_rule_of_range` | Theorem A(b) | for `k >= 1`, `n >= 1`, `m >= k + 1` and (`ceil(n/k) <= 2` or `n + 5 <= 2k + 3ceil(n/k)`) there is a rule with JR and both clauses |
| `exists_rule_n_le_2k_add_4` | Theorem A, last statement | the same for all `k >= 1`, `1 <= n <= 2k + 4`, `m >= k + 1` |
| `exists_rule_6_19` | Theorem A, last statement | the same for `k = 6`, `n = 19`, `m >= 7` |

The proof of `ruleV_shrinks` uses Hall's theorem of Mathlib and a rank function `rk` that is defined by its minimum formula. Its submodularity (`rk_submodular`) and its link to funding (`funded_of_rk`, `rk_of_funded`) are proved in the file.

### NoRule.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `no_rule_elects_X` | Theorem D(c) | for `k >= 4`, `q >= 3`, `m >= 2k - 1`, `n >= 3q + 2k - 3` there are a profile `A`, a set `X` of `k - 1` candidates and a winner `W` of the rule J at `A` with `X` inside `W`, such that no rule with JR for groups of `q` voters and both clauses has a winner at `A` that contains `X` |
| `ruleJ_not_clauseSome` | Theorem D(c) | if also `n < q (k + 1)`, the rule J violates the clause "some" |
| `no_rule_elects_X_ceil` | Theorem D(c) | both statements for `q = ceil(n/k)`, for `k >= 4`, `m >= 2k - 1`, `n >= 3q + 2k - 3` |
| `ruleJ_nonempty`, `ruleJ_JR`, `ruleJ_clauseAll` | Theorem B(a) | as in `LockRule.lean`, the same text |
| `setW_mem_ruleV` | Theorem D(c), Step 4 | for `q >= 3`: at the profile `E` of Table 4 the committee `V = X + r` is a winner of the rule v |
| `no_rule_elects_X_both` | Theorem D(c) | the statement of `no_rule_elects_X` with the same profile, `X` and `W`, and in addition `W` is a winner of the rule v |
| `no_rule_elects_X_both_ceil` | Theorem D(c) | the same for `q = ceil(n/k)`: the first statement of Theorem D(c) as in the paper, with a winner of the rule J and of the rule v that contains `X` |

That `W` is a winner of the rule J contains that `W` has JR. The definitions `Good` and `ruleV` in `NoRule.lean` are the text of `RuleV.lean`. The proof of the last part of `no_rule_elects_X_both` repeats the text of the proof of `no_rule_elects_X`.

### AllCommittees.lean

Candidates a to f are 0 to 5; voters 1 to 8 are 0 to 7. First profile: a, a, b, b, cd, ce, cf, c, the first voter adds bc. Second profile: ab, ab, ab, c, ac, cd, bf, cef, the voter bf adds ac.

| Lean name | Paper | Meaning |
|---|---|---|
| `jr_before` | Proposition 8.1 | first profile: every JR committee contains b and c |
| `ejr_before`, `pjrplus_before` | Proposition 8.1 | first profile: abcd has EJR and PJR+ |
| `ejr_after`, `pjrplus_after` | Proposition 8.1 | after the addition bdef has EJR and PJR+ |
| `all_JR_fails`, `all_PJR_fails`, `all_EJR_fails`, `all_PJRplus_fails` | Proposition 8.1 | the rule "all committees with JR (PJR, EJR, PJR+)" violates the clause "all" for a set disjoint from the ballot |
| `ejrplus_before`, `ejrplus_exists`, `ejrplus_after` | Proposition 8.1(b) | second profile: every EJR+ committee contains a and c, abcd is one; after the addition adef has EJR+ |
| `all_EJRplus_fails` | Proposition 8.1(b) | the rule "all committees with EJR+" violates the clause "all" for a set disjoint from the ballot |
| `all_JR_violates`, `all_PJR_violates`, `all_EJR_violates`, `all_PJRplus_violates`, `all_EJRplus_violates` | Proposition 8.1(a), (b) | `ViolatesAllDisjoint 4` for the five rules: the same violations, together with the statement that the rule has a winner at the old profile |
| `all_EJRplus_clauseSome` | Proposition 8.1, last statement | for all finite types `V`, `C` and all `k`: the rule "all committees with EJR+" satisfies the clause "some" for every `X` |
| `all_EJRplus_clauseAll_singleton` | Proposition 8.1, last statement | for all finite types `V`, `C` and all `k`: if a candidate `x` is in all committees with EJR+, it is in all of them after a voter has added `{x}` |

The finite checks are evaluated by the kernel (`decide +kernel`). The theorems `all_..._fails` say `not ClauseAllDisjoint`; this alone would also hold for a rule without a winner at the old profile, so the theorems `all_..._violates` state the winner as well. The two theorems on the last statement do not show that a committee with EJR+ exists at every profile; the last statement of Proposition 8.1 presupposes this.

### FreeSets.lean

Here `n < q (k + 1)` is the condition `Fintype.card V < q * (k + 1)`, and `m = Fintype.card C`.

| Lean name | Paper | Meaning |
|---|---|---|
| `free_union` | Lemma 5.1 | for `q >= 1`: if `T` is free and `D` is funded by voters who approve nothing in `T`, then `T` and `D` are disjoint and their union is free |
| `ruleF_nonempty`, `free_jr` | Lemma 5.2 | for `n < q (k + 1)`, `m >= k`: F has a winner at every profile; a free set with at least `k` members has JR for groups of `q` voters |
| `free_union_of_forall` | Lemma 5.3 | for `q >= 1`: if `X` is inside all winners of F and `T` is free, the union of `T` and `X` is free |
| `ruleF_subset_ruleFstar`, `ruleFstar_subset_ruleFplus` | Theorem 5.4 | the winners of F are winners of F*, and for `q >= 1` the winners of F* are winners of F+ |
| `forall_ruleF_addTo` | Theorem 5.4 | for `q >= 1`: if `X` is inside all winners of F, it is inside all winners of F after a voter has added `X` |
| `between_F_Fplus` | Theorem 5.4 | for `n < q (k + 1)`, `m >= k`: a rule `f` with `F(E)` inside `f(E)` inside `F+(E)` at every profile has non-empty outputs of committees with `k` members, JR for groups of `q` voters and the clause "all" for every `X` |
| `between_F_Fplus_ceil` | Theorem 5.4 | the same for `q = ceil(n/k)`, `k >= 1`, `n >= 1`, `m >= k`: the statement of the paper |
| `ruleF_isRule_JR_clauseAll` | Theorem 5.4 | the three properties for F itself |

The persistence rule P of Section 6 lies between F and F+, so `between_F_Fplus_ceil` gives its non-empty outputs, JR and clause "all" once P is defined; P itself and the clause "some" (Theorem C) are not formalized.

## Not formalized

- Proposition 8.1, last statement: that a committee with EJR+ exists at every profile, which the statement presupposes.
- Section 5: the anonymity and neutrality of F, Theorem 5.5 and what follows it.
- All other statements of the paper: Theorem A(c), Theorem C, Theorem D(a) and (b), Theorem E, Theorem F and the statements that belong to them.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy the five files into a folder `R/cu76` and run, from the project root:

    lake env lean R/cu76/LockRule.lean
    lake env lean R/cu76/RuleV.lean
    lake env lean R/cu76/NoRule.lean
    lake env lean R/cu76/AllCommittees.lean
    lake env lean R/cu76/FreeSets.lean

Expected output of each file: no error, no warning, exit status 0, and one line `'CU76.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]` for each `#print axioms` command at its end (13 lines for `LockRule`, 12 for `RuleV`, 9 for `NoRule`, 20 for `AllCommittees`, 13 for `FreeSets`).

`sh build.sh` in the folder `gen` writes the five files again from the parts. `python R/cu76/gen/check_profiles.py` checks the two small profiles. `python R/cu76/gen/mutate.py`, from the project root, runs the eight mutation tests; every changed file must fail.

Run times on a laptop, two threads: about 40 to 75 seconds for each file.
