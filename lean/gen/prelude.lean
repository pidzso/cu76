import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace CU76

/-! ## Common definitions (the same text in every file of the folder)

`V` is the finite type of voters, `C` the finite type of candidates; a profile is `A : V → Finset C`. -/

section Definitions

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A rule: every profile gets a set of winning committees. -/
abbrev Rule (V C : Type*) := (V → Finset C) → Set (Finset C)

/-- Voter `i` adds the candidates of `X` to the ballot. -/
def addTo (A : V → Finset C) (i : V) (X : Finset C) : V → Finset C :=
  Function.update A i (A i ∪ X)

/-- The output is never empty and consists of committees with `k` members. -/
def IsRule (k : ℕ) (f : Rule V C) : Prop :=
  ∀ A, (f A).Nonempty ∧ ∀ W ∈ f A, #W = k

/-- Clause "all": if `X` is inside every winner, it still is after one voter adds `X`. -/
def ClauseAll (f : Rule V C) : Prop :=
  ∀ (A : V → Finset C) (i : V) (X : Finset C),
    (∀ W ∈ f A, X ⊆ W) → ∀ W ∈ f (addTo A i X), X ⊆ W

/-- Clause "some": if `X` is inside some winner, it still is after one voter adds `X`. -/
def ClauseSome (f : Rule V C) : Prop :=
  ∀ (A : V → Finset C) (i : V) (X : Finset C),
    (∃ W ∈ f A, X ⊆ W) → ∃ W ∈ f (addTo A i X), X ⊆ W

/-- Justified representation for groups of `q` voters: no candidate has `q` supporters who all
approve nothing in `W`. -/
def JR (q : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ c, #{v | c ∈ A v ∧ Disjoint (A v) W} < q

/-- Every winner has justified representation for groups of `q` voters. -/
def HasJR (q : ℕ) (f : Rule V C) : Prop := ∀ A, ∀ W ∈ f A, JR q A W

/-- The set `D` is funded by the voters in `U`: an assignment gives every member of `D` at least
`q` voters of `U` who approve it (a voter is assigned to at most one candidate). -/
def Funded (A : V → Finset C) (q : ℕ) (U : Set V) (D : Finset C) : Prop :=
  ∃ f : V → Option C, (∀ v d, f v = some d → v ∈ U ∧ d ∈ A v) ∧
    ∀ d ∈ D, q ≤ #{v | f v = some d}

end Definitions

