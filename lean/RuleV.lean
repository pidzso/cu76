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

/-! ## The definitions agree with the usual ones -/

section Usual

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- `JR` with `q = ⌈n/k⌉` is the definition with groups of at least `n/k` voters. -/
theorem jr_iff_usual (k : ℕ) (A : V → Finset C) (W : Finset C) :
    JR ⌈(Fintype.card V : ℚ) / k⌉₊ A W ↔
      ∀ G : Finset V, (Fintype.card V : ℚ) / k ≤ #G → (∃ c, ∀ v ∈ G, c ∈ A v) →
        ∃ v ∈ G, ¬ Disjoint (A v) W := by
  constructor
  · rintro h G hG ⟨c, hc⟩
    by_contra hcon
    push Not at hcon
    have h1 := h c
    have h2 : G ⊆ ({v | c ∈ A v ∧ Disjoint (A v) W} : Finset V) := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hc v hv, hcon v hv⟩
    have h3 := card_le_card h2
    have h4 := Nat.ceil_le.2 hG
    omega
  · intro h c
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, hd⟩ := h _ (Nat.ceil_le.1 hcon) ⟨c, fun v hv => by simp at hv; exact hv.1⟩
    simp only [mem_filter, mem_univ, true_and] at hv
    exact hd hv.2

/-- `Funded` says that pairwise disjoint groups of `q` supporters inside `U` can be given to the
members of `D`. -/
theorem funded_iff_groups (A : V → Finset C) (q : ℕ) (U : Set V) (D : Finset C) :
    Funded A q U D ↔ ∃ G : C → Finset V, (∀ d ∈ D, #(G d) = q ∧ ∀ v ∈ G d, v ∈ U ∧ d ∈ A v) ∧
      ∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint (G d) (G e) := by
  classical
  constructor
  · rintro ⟨f, hf, hq⟩
    have h1 : ∀ d, ∃ G : Finset V, d ∈ D → G ⊆ ({v | f v = some d} : Finset V) ∧ #G = q := by
      intro d
      by_cases hd : d ∈ D
      · obtain ⟨G, hG, hc⟩ := exists_subset_card_eq (hq d hd)
        exact ⟨G, fun _ => ⟨hG, hc⟩⟩
      · exact ⟨∅, fun h => absurd h hd⟩
    choose G hG using h1
    refine ⟨G, fun d hd => ⟨(hG d hd).2, fun v hv => ?_⟩, fun d hd e he hne => ?_⟩
    · have := (hG d hd).1 hv
      simp only [mem_filter, mem_univ, true_and] at this
      exact hf v d this
    · rw [Finset.disjoint_left]
      intro v hv hv'
      have h1 := (hG d hd).1 hv
      have h2 := (hG e he).1 hv'
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
  · rintro ⟨G, hG, hd⟩
    refine ⟨fun v => if h : ∃ d ∈ D, v ∈ G d then some h.choose else none, ?_, ?_⟩
    · intro v d h
      by_cases hv : ∃ d ∈ D, v ∈ G d
      · simp only [hv, dite_eq_left] at h
        have h2 := hv.choose_spec
        rw [Option.some.inj h] at h2
        exact (hG d h2.1).2 v h2.2
      · simp only [hv] at h
        simp at h
    · intro d hdD
      rw [← (hG d hdD).1]
      apply card_le_card
      intro v hv
      have hex : ∃ d ∈ D, v ∈ G d := ⟨d, hdD, hv⟩
      simp only [mem_filter, mem_univ, true_and, hex, dite_eq_left, Option.some.injEq]
      by_contra hne
      exact (Finset.disjoint_left.1 (hd _ hex.choose_spec.1 d hdD hne)) hex.choose_spec.2 hv

/-- The group size `q = ⌈n/k⌉`. -/
theorem ceil_facts {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 ≤ ⌈(n : ℚ) / k⌉₊ ∧ n ≤ ⌈(n : ℚ) / k⌉₊ * k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨Nat.ceil_pos.2 (div_pos hn' hk'), ?_⟩
  have h1 := Nat.le_ceil ((n : ℚ) / k)
  rw [div_le_iff₀ hk'] at h1
  exact_mod_cast h1

end Usual

/-! ## Funding: basic facts and merging -/

section Funding

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {A : V → Finset C} {q : ℕ}

theorem Funded.mono {U U' : Set V} {D D' : Finset C} (h : Funded A q U D) (hU : U ⊆ U')
    (hD : D' ⊆ D) : Funded A q U' D' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun v d hv => ⟨hU (h1 v d hv).1, (h1 v d hv).2⟩, fun d hd => h2 d (hD hd)⟩

theorem funded_empty (U : Set V) : Funded A q U ∅ :=
  ⟨fun _ => none, by simp, by simp⟩

theorem funded_singleton {U : Set V} {c : C} (S : Finset V) (hq : q ≤ #S)
    (hS : ∀ v ∈ S, v ∈ U ∧ c ∈ A v) : Funded A q U {c} := by
  refine ⟨fun v => if v ∈ S then some c else none, ?_, ?_⟩
  · intro v d h
    by_cases hv : v ∈ S
    · simp only [hv, ite_true, Option.some.injEq] at h
      subst h
      exact hS v hv
    · simp [hv] at h
  · intro d hd
    rw [mem_singleton] at hd
    subst hd
    refine hq.trans (card_le_card fun v hv => ?_)
    simp [hv]

/-- The voters used are different for different candidates: `q |D|` voters of `U` who approve a
member of `D` are needed. -/
theorem Funded.card_le {U : Set V} {D : Finset C} (h : Funded A q U D) (S : Finset V)
    (hS : ∀ v ∈ U, ∀ d ∈ D, d ∈ A v → v ∈ S) : q * #D ≤ #S := by
  obtain ⟨f, h1, h2⟩ := h
  calc q * #D = ∑ _d ∈ D, q := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ D, #{v | f v = some d} := sum_le_sum h2
    _ = #(D.biUnion fun d => ({v | f v = some d} : Finset V)) := by
        rw [card_biUnion]
        intro d _ e _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [mem_filter, mem_univ, true_and] at hv hv'
        exact hne (Option.some.inj (hv.symm.trans hv'))
    _ ≤ #S := by
        apply card_le_card
        intro v hv
        simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hv
        obtain ⟨d, hd, hv⟩ := hv
        exact hS v (h1 v d hv).1 d hd (h1 v d hv).2

theorem Funded.card_le_univ {U : Set V} {D : Finset C} (h : Funded A q U D) :
    q * #D ≤ Fintype.card V := h.card_le univ (fun v _ _ _ _ => mem_univ v)

/-- Merging: if the voters of `U1` approve nothing in `D2`, the two assignments use different
voters. -/
theorem Funded.merge {U1 U2 : Set V} {D1 D2 : Finset C} (h1 : Funded A q U1 D1)
    (h2 : Funded A q U2 D2) (h : ∀ v ∈ U1, Disjoint (A v) D2) :
    Funded A q (U1 ∪ U2) (D1 ∪ D2) := by
  classical
  obtain ⟨f, hf, hfq⟩ := h1
  obtain ⟨g, hg, hgq⟩ := h2
  refine ⟨fun v => if ∃ d ∈ D2, g v = some d then g v else f v, ?_, ?_⟩
  · intro v d hv
    beta_reduce at hv
    by_cases hc : ∃ d ∈ D2, g v = some d
    · rw [ite_eq_left hc] at hv
      exact ⟨Or.inr (hg v d hv).1, (hg v d hv).2⟩
    · rw [ite_eq_right hc] at hv
      exact ⟨Or.inl (hf v d hv).1, (hf v d hv).2⟩
  · intro d hd
    by_cases hd2 : d ∈ D2
    · refine (hgq d hd2).trans (card_le_card fun v hv => ?_)
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [ite_eq_left ⟨d, hd2, hv⟩]
      exact hv
    · have hd1 : d ∈ D1 := by
        rcases mem_union.1 hd with h | h
        · exact h
        · exact absurd h hd2
      refine (hfq d hd1).trans (card_le_card fun v hv => ?_)
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [ite_eq_right]
      · exact hv
      · rintro ⟨e, he, hge⟩
        exact (Finset.disjoint_left.1 (h v (hf v d hv).1)) (hg v e hge).2 he

theorem addTo_apply_ne {i v : V} (h : v ≠ i) (X : Finset C) : addTo A i X v = A v := by
  simp [addTo, h]

theorem addTo_apply_self (i : V) (X : Finset C) : addTo A i X i = A i ∪ X := by
  simp [addTo]

theorem subset_addTo (i : V) (X : Finset C) (v : V) : A v ⊆ addTo A i X v := by
  by_cases h : v = i
  · subst h; rw [addTo_apply_self]; exact subset_union_left
  · rw [addTo_apply_ne h]

/-! ### Permuting the voters and renaming the candidates -/

theorem Funded.comp_perm {U : Set V} {D : Finset C} (h : Funded A q U D) (σ : Equiv.Perm V) :
    Funded (A ∘ σ) q (σ ⁻¹' U) D := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f ∘ σ, fun v d hv => h1 (σ v) d hv, fun d hd => (h2 d hd).trans_eq ?_⟩
  symm
  apply card_bij (fun v _ => σ v)
  · intro v hv; simpa using hv
  · intro a _ b _ h; exact σ.injective h
  · intro v hv; exact ⟨σ.symm v, by simpa using hv, by simp⟩

/-- Rename the candidates of a profile. -/
def rename (π : Equiv.Perm C) (A : V → Finset C) : V → Finset C :=
  fun v => (A v).map π.toEmbedding

theorem disjoint_map_symm (π : Equiv.Perm C) (S T : Finset C) :
    Disjoint (S.map π.toEmbedding) T ↔ Disjoint S (T.map π.symm.toEmbedding) := by
  simp only [Finset.disjoint_left, mem_map_equiv, Equiv.symm_symm]
  constructor
  · intro h a ha hb; exact h (by simpa using ha) hb
  · intro h a ha hb; exact h ha (by simpa using hb)

theorem Funded.rename {U : Set V} {D : Finset C} (h : Funded A q U D) (π : Equiv.Perm C) :
    Funded (rename π A) q U (D.map π.toEmbedding) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun v => (f v).map π, ?_, ?_⟩
  · intro v d hv
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact ⟨(h1 v c hc).1, by simpa [CU76.rename] using (h1 v c hc).2⟩
  · intro d hd
    rw [mem_map_equiv] at hd
    refine (h2 _ hd).trans (card_le_card fun v hv => ?_)
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    simp [hv]

theorem rename_symm (π : Equiv.Perm C) (A : V → Finset C) :
    rename π.symm (rename π A) = A := by
  funext v
  ext c
  simp [rename]

end Funding


/-! ## The rule v -/

section RuleV

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- `P` is `W`-good: it is not empty, and its members get disjoint groups of `q` voters who approve
"their" member and approve inside `W` only members of `P`. -/
def Good (q : ℕ) (A : V → Finset C) (W P : Finset C) : Prop :=
  P.Nonempty ∧ Funded A q {v | A v ∩ W ⊆ P} P

/-- The rule v: the committees `W` with `k` members such that every `W`-good set is inside `W`. -/
def ruleV (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ ∀ P, Good q A W P → P ⊆ W}

variable {k q : ℕ} {A : V → Finset C}

theorem fund_union {W P P' : Finset C} (h : Funded A q {v | A v ∩ W ⊆ P} P)
    (h' : Funded A q {v | A v ∩ W ⊆ P'} P') (hs : P \ P' ⊆ W) :
    Funded A q {v | A v ∩ W ⊆ P ∪ P'} (P ∪ P') := by
  refine (h'.merge (h.mono subset_rfl (sdiff_subset (t := P'))) ?_).mono ?_ ?_
  · intro v hv
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact (mem_sdiff.1 hc').2 (hv (mem_inter.2 ⟨hc, hs hc'⟩))
  · rintro v (hv | hv)
    · exact Subset.trans hv subset_union_right
    · exact Subset.trans hv subset_union_left
  · intro c hc
    simp only [mem_union, mem_sdiff] at hc ⊢
    tauto

theorem fund_transfer {W W' P : Finset C} (h : Funded A q {v | A v ∩ W ⊆ P} P)
    (hs : W' ⊆ W ∪ P) : Funded A q {v | A v ∩ W' ⊆ P} P := by
  refine h.mono (fun v hv c hc => ?_) subset_rfl
  rw [mem_inter] at hc
  rcases mem_union.1 (hs hc.2) with h1 | h1
  · exact hv (mem_inter.2 ⟨hc.1, h1⟩)
  · exact h1

theorem q_pos (hn : Fintype.card V < q * (k + 1)) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp at hn
  · exact h

theorem fund_card_le {U : Set V} {P : Finset C} (hn : Fintype.card V < q * (k + 1))
    (h : Funded A q U P) : #P ≤ k := by
  have h1 := h.card_le_univ
  by_contra hcon
  have := Nat.mul_le_mul_left q (by omega : k + 1 ≤ #P)
  omega

/-- Growth: a set that is empty or `W`-good, inside the committee `W`, is inside some winner. -/
theorem growth (hn : Fintype.card V < q * (k + 1)) : ∀ (t : ℕ) (W R : Finset C), k - #R = t →
    #W = k → R ⊆ W → Funded A q {v | A v ∩ W ⊆ R} R → ∃ W' ∈ ruleV k q A, R ⊆ W' := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro W R ht hW hRW hR
    by_cases hwin : W ∈ ruleV k q A
    · exact ⟨W, hwin, hRW⟩
    · have h1 : ∃ P, Good q A W P ∧ ¬ P ⊆ W := by
        by_contra hcon
        push Not at hcon
        exact hwin ⟨hW, hcon⟩
      obtain ⟨P, ⟨_, hP⟩, hPW⟩ := h1
      have hQ := fund_union hR hP (sdiff_subset.trans hRW)
      have hQk := fund_card_le hn hQ
      have hlt : #R < #(R ∪ P) := by
        apply card_lt_card
        refine ⟨subset_union_left, fun h => hPW ?_⟩
        exact (subset_union_right.trans h).trans hRW
      obtain ⟨W', h2, h3, h4⟩ := exists_subsuperset_card_eq
        (subset_union_right : R ∪ P ⊆ W ∪ (R ∪ P)) hQk
        (by rw [← hW]; exact card_le_card subset_union_left)
      obtain ⟨W'', h5, h6⟩ := ih (k - #(R ∪ P)) (by omega) W' (R ∪ P) rfl h4 h2
        (fund_transfer hQ h3)
      exact ⟨W'', h5, subset_union_left.trans h6⟩

/-- The rule v has non-empty outputs, all of them committees with `k` members. -/
theorem ruleV_nonempty [Fintype C] (hn : Fintype.card V < q * (k + 1))
    (hm : k + 1 ≤ Fintype.card C) : IsRule k (ruleV k q : Rule V C) := by
  intro A
  refine ⟨?_, fun W hW => hW.1⟩
  obtain ⟨W, _, hW⟩ := exists_subset_card_eq (s := (univ : Finset C)) (n := k)
    (by rw [card_univ]; omega)
  obtain ⟨W', hW', _⟩ := growth (A := A) hn _ W ∅ rfl hW (empty_subset _) (funded_empty _)
  exact ⟨W', hW'⟩

/-- Every winner of the rule v has JR for groups of `q` voters. -/
theorem ruleV_JR (hq : 1 ≤ q) : HasJR q (ruleV k q : Rule V C) := by
  intro A W hW c
  by_contra hcon
  push Not at hcon
  have hf : Funded A q {v | A v ∩ W ⊆ {c}} {c} := by
    refine funded_singleton _ hcon fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    refine ⟨?_, hv.1⟩
    rw [Set.mem_ofPred_eq, disjoint_iff_inter_eq_empty.1 hv.2]
    exact empty_subset _
  have hc := hW.2 {c} ⟨singleton_nonempty c, hf⟩ (mem_singleton_self c)
  obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hq hcon)
  simp only [mem_filter, mem_univ, true_and] at hv
  exact Finset.disjoint_left.1 hv.2 hv.1 hc

/-- The rule v satisfies the clause "some" for every set `X`. -/
theorem ruleV_clauseSome (hn : Fintype.card V < q * (k + 1)) :
    ClauseSome (ruleV k q : Rule V C) := by
  rintro A i X ⟨W, hW, hXW⟩
  by_cases hwin : W ∈ ruleV k q (addTo A i X)
  · exact ⟨W, hwin, hXW⟩
  · have h1 : ∃ P, Good q (addTo A i X) W P ∧ ¬ P ⊆ W := by
      by_contra hcon
      push Not at hcon
      exact hwin ⟨hW.1, hcon⟩
    obtain ⟨P, ⟨hPne, hP⟩, hPW⟩ := h1
    have hXP : X ⊆ P := by
      by_contra hXP
      apply hPW
      apply hW.2 P ⟨hPne, ?_⟩
      obtain ⟨f, h3, h4⟩ := hP
      refine ⟨f, fun v d hv => ?_, h4⟩
      have h5 := h3 v d hv
      by_cases hi : v = i
      · subst hi
        exfalso
        apply hXP
        have h6 := h5.1
        rw [Set.mem_ofPred_eq, addTo_apply_self] at h6
        exact fun c hc => h6 (mem_inter.2 ⟨mem_union_right _ hc, hXW hc⟩)
      · rw [Set.mem_ofPred_eq, addTo_apply_ne hi] at h5
        exact h5
    obtain ⟨W', h2, h3, h4⟩ := exists_subsuperset_card_eq
      (subset_union_right : P ⊆ W ∪ P) (fund_card_le hn hP)
      (by rw [← hW.1]; exact card_le_card subset_union_left)
    obtain ⟨W'', h5, h6⟩ := growth hn _ W' P rfl h4 h2 (fund_transfer hP h3)
    exact ⟨W'', h5, hXP.trans h6⟩

theorem Good.comp_perm {W P : Finset C} (h : Good q A W P) (σ : Equiv.Perm V) :
    Good q (A ∘ σ) W P := ⟨h.1, h.2.comp_perm σ⟩

/-- The rule v is anonymous: a permutation of the voters does not change the winners. -/
theorem ruleV_anonymous (σ : Equiv.Perm V) (A : V → Finset C) :
    ruleV k q (A ∘ σ) = ruleV k q A := by
  ext W
  refine and_congr_right fun _ => forall_congr' fun P => ?_
  have : Good q (A ∘ σ) W P ↔ Good q A W P := by
    refine ⟨fun h => ?_, fun h => h.comp_perm σ⟩
    have := h.comp_perm σ.symm
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  rw [this]

theorem Good.rename {W P : Finset C} (h : Good q A W P) (π : Equiv.Perm C) :
    Good q (rename π A) (W.map π.toEmbedding) (P.map π.toEmbedding) := by
  refine ⟨h.1.map, (h.2.rename π).mono (fun v hv => ?_) subset_rfl⟩
  rw [Set.mem_ofPred_eq, CU76.rename, ← map_inter]
  exact map_subset_map.2 hv

theorem mem_ruleV_rename {W : Finset C} (h : W ∈ ruleV k q A) (π : Equiv.Perm C) :
    W.map π.toEmbedding ∈ ruleV k q (rename π A) := by
  refine ⟨by rw [card_map]; exact h.1, fun P hP => ?_⟩
  have h1 := hP.rename π.symm
  rw [rename_symm] at h1
  have h2 : (W.map π.toEmbedding).map π.symm.toEmbedding = W := by ext c; simp
  rw [h2] at h1
  intro c hc
  have hc' : π.symm c ∈ P.map π.symm.toEmbedding := by simpa using hc
  have h3 := h.2 _ h1 hc'
  simpa using h3

/-- The rule v is neutral: renaming the candidates renames the winners. -/
theorem ruleV_neutral (π : Equiv.Perm C) (A : V → Finset C) (W : Finset C) :
    W.map π.toEmbedding ∈ ruleV k q (rename π A) ↔ W ∈ ruleV k q A := by
  refine ⟨fun h => ?_, fun h => mem_ruleV_rename h π⟩
  have h1 := mem_ruleV_rename h π.symm
  rw [rename_symm] at h1
  have h2 : (W.map π.toEmbedding).map π.symm.toEmbedding = W := by ext c; simp
  rwa [h2] at h1

end RuleV


/-! ## Hall's condition and a rank function given by its minimum formula -/

section Rank

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The voters of `N` who approve a member of `D`. -/
def app (A : V → Finset C) (N : Finset V) (D : Finset C) : Finset V :=
  {v ∈ N | ¬ Disjoint (A v) D}

theorem mem_app {A : V → Finset C} {N : Finset V} {D : Finset C} {v : V} :
    v ∈ app A N D ↔ v ∈ N ∧ ∃ c ∈ D, c ∈ A v := by
  simp only [app, mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨h1, c, h2, h3⟩; exact ⟨h1, c, h3, h2⟩
  · rintro ⟨h1, c, h2, h3⟩; exact ⟨h1, c, h3, h2⟩

/-- The rank of `Q` in the voter set `N`, `q` slots per candidate: by Hall's theorem this minimum is
the largest number of slots of members of `Q` that can be given to different supporters in `N`.
Only the properties below are used. -/
def rk (A : V → Finset C) (q : ℕ) (N : Finset V) (Q : Finset C) : ℕ :=
  Q.powerset.inf' ⟨∅, empty_mem_powerset Q⟩ fun D => q * #(Q \ D) + #(app A N D)

variable {A A' : V → Finset C} {q : ℕ}

theorem rk_le {N : Finset V} {Q D : Finset C} (h : D ⊆ Q) :
    rk A q N Q ≤ q * #(Q \ D) + #(app A N D) :=
  inf'_le _ (mem_powerset.2 h)

theorem exists_rk (A : V → Finset C) (q : ℕ) (N : Finset V) (Q : Finset C) :
    ∃ D ⊆ Q, rk A q N Q = q * #(Q \ D) + #(app A N D) := by
  obtain ⟨D, h1, h2⟩ := exists_mem_eq_inf' (s := Q.powerset) ⟨∅, empty_mem_powerset Q⟩
    fun D => q * #(Q \ D) + #(app A N D)
  exact ⟨D, mem_powerset.1 h1, h2⟩

theorem rk_le_card (N : Finset V) (Q : Finset C) : rk A q N Q ≤ #N := by
  refine (rk_le subset_rfl).trans ?_
  have h : Q \ Q = ∅ := by simp
  rw [h, card_empty, mul_zero, zero_add]
  exact card_le_card fun v hv => (mem_app.1 hv).1

/-- Hall's theorem: if every `D ⊆ Q` has at least `q |D|` supporters in `N`, then `Q` is funded by
`N`. -/
theorem funded_of_hall {N : Finset V} {Q : Finset C} (h : ∀ D ⊆ Q, q * #D ≤ #(app A N D)) :
    Funded A q (N : Set V) Q := by
  classical
  have h1 : ∃ f : Q × Fin q → V, Function.Injective f ∧
      ∀ x, f x ∈ ({v ∈ N | (x.1 : C) ∈ A v} : Finset V) := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
    intro s
    set D : Finset C := s.image fun x => (x.1 : C) with hD
    have h2 : #s ≤ q * #D := by
      have : s ⊆ (s.image Prod.fst) ×ˢ (univ : Finset (Fin q)) := by
        intro x hx
        exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩
      have h3 := card_le_card this
      rw [card_product, card_univ, Fintype.card_fin] at h3
      have h4 : #D = #(s.image Prod.fst) := by
        rw [hD, ← card_image_of_injective (s.image Prod.fst) Subtype.val_injective, image_image]
        rfl
      rw [h4, mul_comm]
      exact h3
    refine h2.trans ((h D ?_).trans (card_le_card ?_))
    · intro c hc
      obtain ⟨x, _, rfl⟩ := mem_image.1 hc
      exact x.1.2
    · intro v hv
      obtain ⟨hvN, c, hc, hcv⟩ := mem_app.1 hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hvN, hcv⟩⟩
  obtain ⟨f, hf, hfm⟩ := h1
  rw [funded_iff_groups]
  refine ⟨fun d => if hd : d ∈ Q then univ.image fun j => f (⟨d, hd⟩, j) else ∅, ?_, ?_⟩
  · intro d hd
    simp only [hd, dite_true]
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b hab
      exact (Prod.mk.inj (hf hab)).2
    · intro v hv
      obtain ⟨j, _, rfl⟩ := mem_image.1 hv
      have := mem_filter.1 (hfm (⟨d, hd⟩, j))
      exact ⟨this.1, this.2⟩
  · intro d hd e he hne
    simp only [hd, he, dite_true]
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hv
    obtain ⟨j', _, h2⟩ := mem_image.1 hv'
    have := (Prod.mk.inj (hf h2)).1
    exact hne (congrArg Subtype.val this).symm

/-- Full rank means funded. -/
theorem funded_of_rk {N : Finset V} {Q : Finset C} (h : q * #Q ≤ rk A q N Q) :
    Funded A q (N : Set V) Q := by
  apply funded_of_hall
  intro D hD
  have h1 := h.trans (rk_le hD)
  have h2 := card_sdiff_add_card_eq_card hD
  rw [← h2, mul_add] at h1
  omega

/-- Funded sets have full rank. -/
theorem rk_of_funded {N : Finset V} {Q : Finset C} (h : Funded A q (N : Set V) Q) :
    q * #Q ≤ rk A q N Q := by
  obtain ⟨D, hD, h1⟩ := exists_rk A q N Q
  have h2 := (h.mono subset_rfl hD).card_le (app A N D)
    (fun v hv d hd hdv => mem_app.2 ⟨hv, d, hd, hdv⟩)
  have h3 := card_sdiff_add_card_eq_card hD
  rw [h1, ← h3, mul_add]
  omega

/-- The rank is submodular. -/
theorem rk_submodular (N : Finset V) (Q1 Q2 : Finset C) :
    rk A q N (Q1 ∪ Q2) + rk A q N (Q1 ∩ Q2) ≤ rk A q N Q1 + rk A q N Q2 := by
  obtain ⟨D1, h1, e1⟩ := exists_rk A q N Q1
  obtain ⟨D2, h2, e2⟩ := exists_rk A q N Q2
  have l1 := rk_le (A := A) (q := q) (N := N) (union_subset_union h1 h2)
  have l2 := rk_le (A := A) (q := q) (N := N) (inter_subset_inter h1 h2)
  have c1 : #(app A N (D1 ∪ D2)) + #(app A N (D1 ∩ D2)) ≤ #(app A N D1) + #(app A N D2) := by
    rw [← card_union_add_card_inter (app A N D1) (app A N D2)]
    apply add_le_add <;> apply card_le_card
    · intro v hv
      obtain ⟨hN, c, hc, hcv⟩ := mem_app.1 hv
      rcases mem_union.1 hc with hc | hc
      · exact mem_union_left _ (mem_app.2 ⟨hN, c, hc, hcv⟩)
      · exact mem_union_right _ (mem_app.2 ⟨hN, c, hc, hcv⟩)
    · intro v hv
      obtain ⟨hN, c, hc, hcv⟩ := mem_app.1 hv
      rw [mem_inter] at hc
      exact mem_inter.2 ⟨mem_app.2 ⟨hN, c, hc.1, hcv⟩, mem_app.2 ⟨hN, c, hc.2, hcv⟩⟩
  have c2 : #((Q1 ∪ Q2) \ (D1 ∪ D2)) + #((Q1 ∩ Q2) \ (D1 ∩ D2)) ≤ #(Q1 \ D1) + #(Q2 \ D2) := by
    rw [← card_union_add_card_inter (Q1 \ D1) (Q2 \ D2)]
    have e3 : #((Q1 ∪ Q2) \ (D1 ∪ D2)) + #((Q1 ∩ Q2) \ (D1 ∩ D2)) =
        #((Q1 ∪ Q2) \ (D1 ∪ D2) ∪ (Q1 ∩ Q2) \ (D1 ∩ D2)) +
        #((Q1 ∪ Q2) \ (D1 ∪ D2) ∩ ((Q1 ∩ Q2) \ (D1 ∩ D2))) :=
      (card_union_add_card_inter _ _).symm
    rw [e3]
    apply add_le_add <;> apply card_le_card
    · intro c hc
      have a1 := @h1 c
      have a2 := @h2 c
      simp only [mem_union, mem_inter, mem_sdiff] at hc ⊢
      tauto
    · intro c hc
      simp only [mem_union, mem_inter, mem_sdiff] at hc ⊢
      tauto
  have c3 := Nat.mul_le_mul_left q c2
  rw [mul_add, mul_add] at c3
  omega

/-- Comparison of two ranks: the voters outside `S` lose nothing. -/
theorem rk_transfer {N N' S : Finset V} {Q Q' : Finset C}
    (h : ∀ v ∈ N, v ∉ S → v ∈ N' ∧ ∀ c ∈ Q, c ∈ A v → c ∈ Q' ∧ c ∈ A' v) :
    rk A q N Q ≤ #S + rk A' q N' Q' := by
  obtain ⟨D, hD, e⟩ := exists_rk A' q N' Q'
  have h1 : Q ∩ D ∪ Q \ Q' ⊆ Q := union_subset inter_subset_left sdiff_subset
  refine (rk_le h1).trans ?_
  rw [e]
  have h2 : #(Q \ (Q ∩ D ∪ Q \ Q')) ≤ #(Q' \ D) := by
    apply card_le_card
    intro c hc
    simp only [mem_union, mem_inter, mem_sdiff] at hc ⊢
    tauto
  have h3 : #(app A N (Q ∩ D ∪ Q \ Q')) ≤ #S + #(app A' N' D) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro v hv
    obtain ⟨hN, c, hc, hcv⟩ := mem_app.1 hv
    by_cases hS : v ∈ S
    · exact mem_union_left _ hS
    · obtain ⟨h4, h5⟩ := h v hN hS
      have h6 := h5 c (h1 hc) hcv
      refine mem_union_right _ (mem_app.2 ⟨h4, c, ?_, h6.2⟩)
      simp only [mem_union, mem_inter, mem_sdiff] at hc
      tauto
  have := Nat.mul_le_mul_left q h2
  omega

/-- If every single candidate of `O` raises the rank over `Q` by at most `q - 1`, then `O` raises it
by at most `(q - 1) |O|`. -/
theorem rk_union_le {N : Finset V} {Q : Finset C} {a : ℤ} (O : Finset C)
    (h0 : rk A q N Q = q * #Q)
    (h : ∀ c ∈ O, (rk A q N (insert c Q) : ℤ) ≤ q * #Q + a) (hd : Disjoint O Q) :
    (rk A q N (Q ∪ O) : ℤ) ≤ q * #Q + a * #O := by
  induction O using Finset.induction_on with
  | empty => simp [h0]
  | insert c O hc ih =>
    rw [disjoint_insert_left] at hd
    have h1 := ih (fun d hd => h d (mem_insert_of_mem hd)) hd.2
    have h2 := h c (mem_insert_self c O)
    have h3 := rk_submodular (A := A) (q := q) N (Q ∪ O) (insert c Q)
    have e1 : (Q ∪ O) ∪ insert c Q = Q ∪ insert c O := by ext; simp
    have e2 : (Q ∪ O) ∩ insert c Q = Q := by
      ext d
      simp only [mem_inter, mem_union, mem_insert]
      constructor
      · rintro ⟨h4, h5 | h5⟩
        · subst h5
          exact h4.resolve_right hc
        · exact h5
      · intro h; exact ⟨Or.inl h, Or.inr h⟩
    rw [e1, e2, h0] at h3
    rw [card_insert_of_notMem hc]
    push_cast
    zify at h3
    linarith

end Rank


/-! ## The largest funded part of a committee, one exchange, and the walk -/

section Shrink

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The voters who approve inside `B` only members of `D`. -/
def loyal (A : V → Finset C) (B D : Finset C) : Finset V := {v | A v ∩ B ⊆ D}

theorem mem_loyal {A : V → Finset C} {B D : Finset C} {v : V} :
    v ∈ loyal A B D ↔ A v ∩ B ⊆ D := by simp [loyal]

theorem coe_loyal (A : V → Finset C) (B D : Finset C) :
    (loyal A B D : Set V) = {v | A v ∩ B ⊆ D} := by ext; simp [loyal]

/-- Loyal voters minus the `q |D|` voters that `D` needs. -/
def phi (A : V → Finset C) (q : ℕ) (B D : Finset C) : ℤ := #(loyal A B D) - q * #D

variable {k q : ℕ} {A : V → Finset C}

theorem phi_supermodular (B D1 D2 : Finset C) :
    phi A q B D1 + phi A q B D2 ≤ phi A q B (D1 ∪ D2) + phi A q B (D1 ∩ D2) := by
  have h1 : #(loyal A B D1) + #(loyal A B D2) ≤
      #(loyal A B (D1 ∪ D2)) + #(loyal A B (D1 ∩ D2)) := by
    rw [← card_union_add_card_inter (loyal A B D1)]
    apply add_le_add <;> apply card_le_card
    · intro v hv
      rcases mem_union.1 hv with h | h <;> rw [mem_loyal] at h ⊢
      · exact h.trans subset_union_left
      · exact h.trans subset_union_right
    · intro v hv
      rw [mem_inter, mem_loyal, mem_loyal] at hv
      rw [mem_loyal]
      exact subset_inter hv.1 hv.2
  have h2 := card_union_add_card_inter D1 D2
  have h3 : (q : ℤ) * #(D1 ∪ D2) + q * #(D1 ∩ D2) = q * #D1 + q * #D2 := by
    rw [← mul_add, ← mul_add]
    exact_mod_cast congrArg (q * ·) h2
  unfold phi
  zify at h1
  linarith

/-- `D` is the largest maximiser of `phi` on the subsets of `B`. -/
def Core (A : V → Finset C) (q : ℕ) (B D : Finset C) : Prop :=
  D ⊆ B ∧ (∀ D' ⊆ B, phi A q B D' ≤ phi A q B D) ∧
    ∀ D' ⊆ B, phi A q B D' = phi A q B D → D' ⊆ D

theorem exists_core (A : V → Finset C) (q : ℕ) (B : Finset C) : ∃ D, Core A q B D := by
  obtain ⟨D0, h0, hmax⟩ := exists_max_image B.powerset (phi A q B) ⟨∅, empty_mem_powerset B⟩
  obtain ⟨D, hD, hcard⟩ := exists_max_image
    ({D ∈ B.powerset | phi A q B D = phi A q B D0}) card ⟨D0, by simpa using mem_powerset.1 h0⟩
  simp only [mem_filter, mem_powerset] at hD hmax hcard
  refine ⟨D, hD.1, fun D' h => hD.2 ▸ hmax D' h, fun D' h1 h2 => ?_⟩
  have h3 := phi_supermodular (A := A) (q := q) B D' D
  have h4 := hmax (D' ∪ D) (union_subset h1 hD.1)
  have h5 := hmax (D' ∩ D) (inter_subset_left.trans h1)
  have h6 := hcard (D' ∪ D) ⟨union_subset h1 hD.1, by linarith [hD.2]⟩
  have h7 : D = D' ∪ D := eq_of_subset_of_card_le subset_union_right h6
  rw [h7]
  exact subset_union_left

variable {B D : Finset C}

/-- The change of `phi` when `S` is added to the core. -/
def psi (A : V → Finset C) (q : ℕ) (B D S : Finset C) : ℤ := phi A q B (D ∪ S) - phi A q B D

theorem Core.psi_nonpos (h : Core A q B D) {S : Finset C} (hS : S ⊆ B) : psi A q B D S ≤ 0 := by
  have := h.2.1 (D ∪ S) (union_subset h.1 hS)
  unfold psi
  linarith

theorem Core.psi_neg (h : Core A q B D) {S : Finset C} (hS : S ⊆ B \ D) (hne : S.Nonempty) :
    psi A q B D S ≤ -1 := by
  have h1 : D ∪ S ⊆ B := union_subset h.1 (hS.trans sdiff_subset)
  have h2 := h.2.1 (D ∪ S) h1
  have h3 : phi A q B (D ∪ S) ≠ phi A q B D := by
    intro h4
    obtain ⟨c, hc⟩ := hne
    exact (mem_sdiff.1 (hS hc)).2 (h.2.2 _ h1 h4 (mem_union_right _ hc))
  unfold psi
  have := lt_of_le_of_ne h2 h3
  omega

/-- A loyal voter of the core approves no other member of the committee. -/
theorem notMem_of_loyal {v : V} (hv : v ∈ loyal A B D) {c : C} (hc : c ∈ B \ D) : c ∉ A v := by
  intro h
  rw [mem_sdiff] at hc
  exact hc.2 (mem_loyal.1 hv (mem_inter.2 ⟨h, hc.1⟩))

theorem card_loyal_sdiff (S : Finset C) (hd : Disjoint D S) :
    (#(loyal A B (D ∪ S) \ loyal A B D) : ℤ) = psi A q B D S + q * #S := by
  have h1 : loyal A B D ⊆ loyal A B (D ∪ S) := fun v hv => by
    rw [mem_loyal] at hv ⊢
    exact hv.trans subset_union_left
  have h2 := card_sdiff_add_card_eq_card h1
  unfold psi phi
  rw [card_union_of_disjoint hd]
  push_cast
  zify at h2
  linarith

/-- The core is funded by its loyal voters. -/
theorem Core.funded (h : Core A q B D) : Funded A q (loyal A B D : Set V) D := by
  apply funded_of_hall
  intro S hS
  have h1 := h.2.1 (D \ S) (sdiff_subset.trans h.1)
  have h2 : app A (loyal A B D) S = loyal A B D \ loyal A B (D \ S) := by
    ext v
    rw [mem_app, mem_sdiff, mem_loyal, mem_loyal]
    constructor
    · rintro ⟨h3, c, hc, hcv⟩
      exact ⟨h3, fun h4 => (mem_sdiff.1 (h4 (mem_inter.2 ⟨hcv, h.1 (hS hc)⟩))).2 hc⟩
    · rintro ⟨h3, h4⟩
      refine ⟨h3, ?_⟩
      by_contra hcon
      push Not at hcon
      exact h4 fun c hc => mem_sdiff.2 ⟨h3 hc, fun hcS => hcon c hcS (mem_inter.1 hc).1⟩
  have h3 : loyal A B (D \ S) ⊆ loyal A B D := fun v hv => by
    rw [mem_loyal] at hv ⊢
    exact hv.trans sdiff_subset
  have h4 := card_sdiff_add_card_eq_card h3
  have h5 := card_sdiff_add_card_eq_card hS
  rw [h2]
  unfold phi at h1
  zify at h4 h5 ⊢
  rw [← h5] at h1
  linarith

theorem Core.rk_eq (h : Core A q B D) : rk A q (loyal A B D) D = q * #D := by
  refine le_antisymm ?_ (rk_of_funded h.funded)
  refine (rk_le (empty_subset D)).trans ?_
  simp [app]

/-- The part inside `B` of a set funded by its loyal voters is inside the core. -/
theorem Core.inter_subset (h : Core A q B D) {Q : Finset C}
    (hQ : Funded A q {v | A v ∩ B ⊆ Q} Q) : Q ∩ B ⊆ D := by
  have h1 := h.funded
  rw [coe_loyal] at h1
  have h2 := fund_union h1 hQ (sdiff_subset.trans h.1)
  set S := (Q ∩ B) \ D with hS
  by_contra hcon
  have hne : S.Nonempty := sdiff_nonempty.2 hcon
  have hSB : S ⊆ B \ D := sdiff_subset_sdiff inter_subset_right subset_rfl
  have hSQ : S ⊆ D ∪ Q := (sdiff_subset.trans inter_subset_left).trans subset_union_right
  have h3 := h.psi_neg hSB hne
  have hd : Disjoint D S := disjoint_sdiff
  have h4 := card_loyal_sdiff (A := A) (q := q) (B := B) S hd
  have h5 := (h2.mono subset_rfl hSQ).card_le (loyal A B (D ∪ S) \ loyal A B D) (by
    intro v hv d hd hdv
    rw [mem_sdiff]
    refine ⟨mem_loyal.2 fun c hc => ?_, fun h6 => notMem_of_loyal h6 (hSB hd) hdv⟩
    have h7 := hv hc
    rw [mem_union] at h7 ⊢
    by_cases hcD : c ∈ D
    · exact Or.inl hcD
    · exact Or.inr (mem_sdiff.2 ⟨mem_inter.2 ⟨h7.resolve_left hcD, (mem_inter.1 hc).2⟩, hcD⟩))
  zify at h5
  linarith

theorem loyal_insert {z : C} (hz : z ∉ B) : loyal A B (insert z D) = loyal A B D := by
  ext v
  rw [mem_loyal, mem_loyal]
  constructor
  · intro h c hc
    refine (mem_insert.1 (h hc)).resolve_left ?_
    rintro rfl
    exact hz (mem_inter.1 hc).2
  · intro h
    exact h.trans (subset_insert _ _)

/-- A committee that does not win has a candidate outside that can be added to its core. -/
theorem Core.exists_of_not_win (h : Core A q B D) (hB : #B = k) (hw : B ∉ ruleV k q A) :
    ∃ z ∉ B, Funded A q (loyal A B D : Set V) (insert z D) := by
  have h1 : ∃ P, Good q A B P ∧ ¬ P ⊆ B := by
    by_contra hcon
    push Not at hcon
    exact hw ⟨hB, hcon⟩
  obtain ⟨P, ⟨_, hP⟩, hPB⟩ := h1
  obtain ⟨z, hz, hzB⟩ := not_subset.1 hPB
  have h2 := h.inter_subset hP
  have h3 := h.funded
  rw [coe_loyal] at h3
  refine ⟨z, hzB, (fund_union h3 hP (sdiff_subset.trans h.1)).mono ?_ ?_⟩
  · intro v hv
    rw [mem_coe, mem_loyal]
    intro c hc
    rcases mem_union.1 (hv hc) with h4 | h4
    · exact h4
    · exact h2 (mem_inter.2 ⟨h4, (mem_inter.1 hc).2⟩)
  · exact insert_subset (mem_union_right _ hz) subset_union_left

/-- In a winner no outside candidate can be added to the core. -/
theorem Core.rk_of_win (h : Core A q B D) (hw : B ∈ ruleV k q A) {c : C} (hc : c ∉ B) :
    (rk A q (loyal A B D) (insert c D) : ℤ) ≤ q * #D + (q - 1) := by
  by_contra hcon
  push Not at hcon
  have hcD : c ∉ D := fun h1 => hc (h.1 h1)
  have h1 : q * #(insert c D) ≤ rk A q (loyal A B D) (insert c D) := by
    rw [card_insert_of_notMem hcD]
    zify
    linarith
  have h2 := funded_of_rk h1
  rw [← loyal_insert hc, coe_loyal] at h2
  exact hc (hw.2 _ ⟨insert_nonempty c D, h2⟩ (mem_insert_self c D))

/-- One exchange: `z` comes in and `j` goes out. -/
theorem exchange (h : Core A q B D) {z j : C} (hz : z ∉ B) (hj : j ∈ B \ D)
    (hf : Funded A q (loyal A B D : Set V) (insert z D)) {D' : Finset C}
    (h' : Core A q (insert z (B.erase j)) D') :
    #D + 1 ≤ #D' ∧ ∃ S, j ∈ S ∧ S ⊆ B \ D ∧ ∀ O, Disjoint O (insert z (B.erase j)) →
      (rk A q (loyal A (insert z (B.erase j)) D') (D' ∪ O) : ℤ) - q * #D' ≤
        rk A q (loyal A B D) (D ∪ insert z (O.erase j)) - q * #D + psi A q B D S := by
  rw [mem_sdiff] at hj
  have hzD : z ∉ D := fun h1 => hz (h.1 h1)
  have hzj : z ≠ j := fun h1 => hz (h1 ▸ hj.1)
  have hsub : insert z D ⊆ D' := by
    rw [← loyal_insert hz, coe_loyal] at hf
    have h2 := h'.inter_subset (fund_transfer (W' := insert z (B.erase j)) hf (by
      intro c hc
      simp only [mem_insert, mem_erase, mem_union] at hc ⊢
      tauto))
    refine Subset.trans ?_ h2
    refine subset_inter subset_rfl (insert_subset_insert z fun c hc => ?_)
    exact mem_erase.2 ⟨fun h3 => hj.2 (h3 ▸ hc), h.1 hc⟩
  have hD'B := h'.1
  have hjD' : j ∉ D' := by
    intro h1
    have := hD'B h1
    simp [hzj.symm] at this
  set R := D' \ insert z D with hR
  have hRB : R ⊆ B \ D := by
    intro c hc
    rw [hR, mem_sdiff, mem_insert, not_or] at hc
    have := hD'B hc.1
    simp only [mem_insert, mem_erase] at this
    rw [mem_sdiff]
    tauto
  have hjR : j ∉ R := fun h1 => hjD' (sdiff_subset h1)
  have hcard : #R + (#D + 1) = #D' := by
    rw [← card_insert_of_notMem hzD]
    exact card_sdiff_add_card_eq_card hsub
  refine ⟨by omega, insert j R, mem_insert_self j R,
    insert_subset (mem_sdiff.2 hj) hRB, fun O hO => ?_⟩
  have hdS : Disjoint D (insert j R) := by
    rw [disjoint_insert_right]
    exact ⟨hj.2, disjoint_of_subset_right hRB disjoint_sdiff⟩
  have h3 := card_loyal_sdiff (A := A) (q := q) (B := B) (insert j R) hdS
  rw [card_insert_of_notMem hjR] at h3
  have h4 := rk_transfer (A := A) (A' := A) (q := q)
    (N := loyal A (insert z (B.erase j)) D') (N' := loyal A B D)
    (S := loyal A B (D ∪ insert j R) \ loyal A B D) (Q := D' ∪ O)
    (Q' := D ∪ insert z (O.erase j)) (by
      intro v hv hvS
      have h5 : v ∈ loyal A B (D ∪ insert j R) := by
        rw [mem_loyal] at hv ⊢
        intro c hc
        rw [mem_inter] at hc
        by_cases hcj : c = j
        · simp [hcj]
        · have h6 : c ∈ D' := hv (mem_inter.2 ⟨hc.1, by simp [hcj, hc.2]⟩)
          by_cases h7 : c ∈ D
          · simp [h7]
          · have h8 : c ≠ z := fun h9 => hz (h9 ▸ hc.2)
            simp [hR, h6, h7, h8]
      have h6 : v ∈ loyal A B D := by
        by_contra hcon
        exact hvS (mem_sdiff.2 ⟨h5, hcon⟩)
      refine ⟨h6, fun c hc hcv => ⟨?_, hcv⟩⟩
      have h7 : ∀ c' ∈ B \ D, c ≠ c' := fun c' hc' h8 => notMem_of_loyal h6 hc' (h8 ▸ hcv)
      have h8 : c ≠ j := h7 j (mem_sdiff.2 hj)
      rcases mem_union.1 hc with h9 | h9
      · by_cases h10 : c ∈ R
        · exact absurd rfl (h7 c (hRB h10))
        · rw [hR, mem_sdiff, not_and, not_not] at h10
          have := h10 h9
          simp only [mem_insert] at this
          simp only [mem_union, mem_insert, mem_erase]
          tauto
      · simp [h8, h9])
  have h5 : (#D' : ℤ) = #R + (#D + 1) := by exact_mod_cast hcard.symm
  rw [h5]
  zify at h4
  push_cast at h3
  linarith

/-- If every member of `B` outside the core lies in a set `S` with `psi S ≥ a - q`, then at least
`a` voters per such member are not loyal to the core. -/
theorem Core.cover (h : Core A q B D) {a : ℤ}
    (hS : ∀ j ∈ B \ D, ∃ S, j ∈ S ∧ S ⊆ B \ D ∧ a ≤ q + psi A q B D S) :
    (#(loyal A B D) : ℤ) + a * (#B - #D) ≤ Fintype.card V := by
  have key : ∀ T ⊆ B \ D, ∃ R, T ⊆ R ∧ R ⊆ B \ D ∧ (a - q) * #T ≤ psi A q B D R := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨∅, subset_rfl, empty_subset _, by simp [psi]⟩
    | insert j T hj ih =>
      intro hT
      rw [insert_subset_iff] at hT
      obtain ⟨R, r1, r2, r3⟩ := ih hT.2
      obtain ⟨S, s1, s2, s3⟩ := hS j hT.1
      refine ⟨R ∪ S, insert_subset (mem_union_right _ s1) (r1.trans subset_union_left),
        union_subset r2 s2, ?_⟩
      have h1 := phi_supermodular (A := A) (q := q) B (D ∪ R) (D ∪ S)
      rw [← union_union_distrib_left, ← union_inter_distrib_left] at h1
      have h2 := h.psi_nonpos (S := R ∩ S) ((inter_subset_left.trans r2).trans sdiff_subset)
      rw [card_insert_of_notMem hj]
      push_cast
      unfold psi at *
      linarith
  obtain ⟨R, r1, r2, r3⟩ := key (B \ D) subset_rfl
  have hR : R = B \ D := Subset.antisymm r2 r1
  subst hR
  have h1 := card_loyal_sdiff (A := A) (q := q) (B := B) (B \ D) disjoint_sdiff
  have h2 : (#(loyal A B (D ∪ B \ D) \ loyal A B D) : ℤ) + #(loyal A B D) ≤ Fintype.card V := by
    rw [← card_univ]
    exact_mod_cast (card_union_of_disjoint sdiff_disjoint).symm.trans_le
      (card_le_card (subset_univ (loyal A B (D ∪ B \ D) \ loyal A B D ∪ loyal A B D)))
  have h3 : (#(B \ D) : ℤ) = #B - #D := by
    have := card_sdiff_add_card_eq_card h.1
    zify at this
    linarith
  rw [h3] at h1 r3
  linarith

/-- The property that the walk keeps. -/
def Inv (A : V → Finset C) (q : ℕ) (x : C) (B D : Finset C) : Prop :=
  x ∉ B ∧ 1 ≤ #D ∧ ∀ O, Disjoint O B → x ∈ O →
    (rk A q (loyal A B D) (D ∪ O) : ℤ) - q * #D ≤ (q - 1) * #O

/-- The walk ends at a winner without `x`. -/
theorem walk (hn : Fintype.card V < q * (k + 1))
    (hr : q ≤ 2 ∨ Fintype.card V + 5 ≤ 2 * k + 3 * q) {x : C} :
    ∀ (t : ℕ) (B D : Finset C), k - #D = t → #B = k → Core A q B D → Inv A q x B D →
      ∃ W ∈ ruleV k q A, x ∉ W := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro B D ht hB h hI
    by_cases hw : B ∈ ruleV k q A
    · exact ⟨B, hw, hI.1⟩
    obtain ⟨z, hz, hf⟩ := h.exists_of_not_win hB hw
    have hzD : z ∉ D := fun h1 => hz (h.1 h1)
    have hDk : #D + 1 ≤ k := by
      rw [← card_insert_of_notMem hzD]
      exact fund_card_le hn hf
    have hzx : z ≠ x := by
      rintro rfl
      have h1 := hI.2.2 {z} (disjoint_singleton_left.2 hz) (mem_singleton_self z)
      have h2 := rk_of_funded hf
      rw [union_comm, ← insert_eq, card_singleton] at h1
      rw [card_insert_of_notMem hzD] at h2
      zify at h2
      push_cast at h1
      linarith
    have hne : (B \ D).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h.1]
      omega
    -- the data of the exchange for every `j`
    have hex : ∀ j, ∃ D' S, j ∈ B \ D → Core A q (insert z (B.erase j)) D' ∧ #D + 1 ≤ #D' ∧
        j ∈ S ∧ S ⊆ B \ D ∧ ∀ O, Disjoint O (insert z (B.erase j)) →
          (rk A q (loyal A (insert z (B.erase j)) D') (D' ∪ O) : ℤ) - q * #D' ≤
            rk A q (loyal A B D) (D ∪ insert z (O.erase j)) - q * #D + psi A q B D S := by
      intro j
      by_cases hj : j ∈ B \ D
      · obtain ⟨D', hD'⟩ := exists_core A q (insert z (B.erase j))
        obtain ⟨h1, S, h2, h3, h4⟩ := exchange h hz hj hf hD'
        exact ⟨D', S, fun _ => ⟨hD', h1, h2, h3, h4⟩⟩
      · exact ⟨∅, ∅, fun h1 => absurd h1 hj⟩
    choose D' S hDS using hex
    obtain ⟨j, hj, hmin⟩ := exists_min_image (B \ D) (fun j => psi A q B D (S j)) hne
    obtain ⟨h1, h2, h3, h4, h5⟩ := hDS j hj
    have hneg := h.psi_neg h4 ⟨j, h3⟩
    have hjB := (mem_sdiff.1 hj).1
    have hcov := h.cover (a := q + psi A q B D (S j)) (fun j' hj' =>
      ⟨S j', (hDS j' hj').2.2.1, (hDS j' hj').2.2.2.1, by linarith [hmin j' hj']⟩)
    refine ih (k - #(D' j)) (by omega) (insert z (B.erase j)) (D' j) rfl ?_ h1 ⟨?_, by omega, ?_⟩
    · rw [card_insert_of_notMem (by simp [hz]), card_erase_of_mem hjB]
      omega
    · simp [hzx.symm, hI.1]
    intro O hO hxO
    have hxj : x ≠ j := fun h6 => hI.1 (h6 ▸ hjB)
    have h6 := h5 O hO
    have hO1 : 1 ≤ #O := card_pos.2 ⟨x, hxO⟩
    have hq := q_pos hn
    generalize psi A q B D (S j) = p at *
    rcases le_or_gt ((q : ℤ) + p) 1 with _ | ha'
    · have h7 := hI.2.2 (insert z (O.erase j)) (by
        rw [disjoint_insert_left]
        refine ⟨hz, ?_⟩
        rw [Finset.disjoint_left] at hO ⊢
        intro c hc hcB
        rw [mem_erase] at hc
        exact hO hc.2 (by simp [hc.1, hcB])) (by simp [hxj, hxO])
      have h8 : #(insert z (O.erase j)) ≤ #O + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card (erase_subset _ _)) 1)
      have h9 : ((q : ℤ) - 1) * #(insert z (O.erase j)) ≤ (q - 1) * (#O + 1) := by
        apply mul_le_mul_of_nonneg_left
        · exact_mod_cast h8
        · have : (1 : ℤ) ≤ q := by exact_mod_cast hq
          linarith
      linarith
    · have h7 : (rk A q (loyal A B D) (D ∪ insert z (O.erase j)) : ℤ) ≤ #(loyal A B D) := by
        exact Nat.cast_le.2 (rk_le_card _ _)
      have hr' : (Fintype.card V : ℤ) + 5 ≤ 2 * k + 3 * q := by
        rcases hr with hr | hr
        · have : (q : ℤ) ≤ 2 := by exact_mod_cast hr
          linarith
        · exact_mod_cast hr
      have hD1 : (1 : ℤ) ≤ #D := by exact_mod_cast hI.2.1
      have hDk' : (#D : ℤ) + 1 ≤ k := by exact_mod_cast hDk
      have hO1' : (1 : ℤ) ≤ #O := by exact_mod_cast hO1
      have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
      rw [hB] at hcov
      have h10 : ((q : ℤ) - 1) ≤ (q - 1) * #O := by
        apply le_mul_of_one_le_right _ hO1'
        linarith
      -- `|N| - q |D| + p ≤ n - 2 q - 2 (k - 2)`
      have h11 : 0 ≤ (-p) * ((#D : ℤ) - 1) := mul_nonneg (by linarith) (by linarith)
      have h12 : 0 ≤ ((q : ℤ) + p - 2) * ((k : ℤ) - 2) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- One added candidate: if `x` is in every winner at `A`, then every winner after a voter adds `x`
is a winner at `A`. -/
theorem shrinks_one (hn : Fintype.card V < q * (k + 1))
    (hr : q ≤ 2 ∨ Fintype.card V + 5 ≤ 2 * k + 3 * q) (A : V → Finset C) (i : V) (x : C)
    (hx : ∀ W ∈ ruleV k q A, x ∈ W) :
    ∀ W ∈ ruleV k q (addTo A i {x}), W ∈ ruleV k q A := by
  intro B hB
  by_contra hw
  obtain ⟨D, h⟩ := exists_core A q B
  obtain ⟨u, hu, hf⟩ := h.exists_of_not_win hB.1 hw
  have huD : u ∉ D := fun h1 => hu (h.1 h1)
  -- what is good at `A` for reasons that survive the change
  have hgood : ∀ P, ¬ P ⊆ B → P.Nonempty → ∀ f : V → Option C,
      (∀ v d, f v = some d → (A v ∩ B ⊆ P ∧ (v = i → {x} ∩ B ⊆ P)) ∧ d ∈ A v) →
      ¬ ∀ d ∈ P, q ≤ #{v | f v = some d} := by
    intro P hP hne f h1 h2
    refine hP (hB.2 P ⟨hne, f, fun v d hv => ?_, h2⟩)
    obtain ⟨⟨h3, h4⟩, h5⟩ := h1 v d hv
    refine ⟨?_, subset_addTo i {x} v h5⟩
    by_cases hi : v = i
    · subst hi
      rw [Set.mem_ofPred_eq, addTo_apply_self, union_inter_distrib_right]
      exact union_subset h3 (h4 rfl)
    · rw [Set.mem_ofPred_eq, addTo_apply_ne hi]
      exact h3
  have hPB : ¬ insert u D ⊆ B := fun h1 => hu (h1 (mem_insert_self u D))
  have hloy : ∀ v ∈ (loyal A B D : Set V), A v ∩ B ⊆ insert u D := fun v hv =>
    (mem_loyal.1 hv).trans (subset_insert u D)
  obtain ⟨hxB, hxD⟩ : x ∈ B ∧ x ∉ D := by
    obtain ⟨f, f1, f2⟩ := hf
    by_contra hcon
    refine hgood _ hPB (insert_nonempty u D) f (fun v d hv =>
      ⟨⟨hloy v (f1 v d hv).1, fun _ c hc => ?_⟩, (f1 v d hv).2⟩) f2
    rw [mem_inter, mem_singleton] at hc
    obtain ⟨rfl, hc⟩ := hc
    by_contra h1
    exact hcon ⟨hc, fun h2 => h1 (mem_insert_of_mem h2)⟩
  have hiN : i ∈ loyal A B D := by
    obtain ⟨f, f1, f2⟩ := hf
    by_contra hcon
    refine hgood _ hPB (insert_nonempty u D) f (fun v d hv =>
      ⟨⟨hloy v (f1 v d hv).1, fun h1 => ?_⟩, (f1 v d hv).2⟩) f2
    exact absurd (f1 v d hv).1 (h1 ▸ hcon)
  -- the profile without the ballot of voter `i`
  set A' : V → Finset C := Function.update A i ∅ with hA'
  have hAi : A' i = ∅ := by simp [hA']
  have hAv : ∀ v, v ≠ i → A' v = A v := fun v hv => by simp [hA', hv]
  have hw' : B ∈ ruleV k q A' := by
    refine ⟨hB.1, fun P hP => ?_⟩
    obtain ⟨hne, f, f1, f2⟩ := hP
    by_contra hPB
    refine hgood P hPB hne f (fun v d hv => ?_) f2
    have h1 := f1 v d hv
    have hvi : v ≠ i := by
      rintro rfl
      rw [hAi] at h1
      simp at h1
    rw [Set.mem_ofPred_eq, hAv v hvi] at h1
    exact ⟨⟨h1.1, fun h2 => absurd h2 hvi⟩, h1.2⟩
  obtain ⟨D', h'⟩ := exists_core A' q B
  have hiL : ∀ E, i ∈ loyal A' B E := fun E => by rw [mem_loyal, hAi]; simp
  have hvL : ∀ E v, v ≠ i → (v ∈ loyal A' B E ↔ v ∈ loyal A B E) := fun E v hv => by
    rw [mem_loyal, mem_loyal, hAv v hv]
  have hphi1 : ∀ E, i ∈ loyal A B E → loyal A' B E = loyal A B E := by
    intro E hE
    ext v
    by_cases hv : v = i
    · subst hv; simp [hiL E, hE]
    · exact hvL E v hv
  have hphi2 : ∀ E, i ∉ loyal A B E → loyal A' B E = insert i (loyal A B E) := by
    intro E hE
    ext v
    by_cases hv : v = i
    · subst hv; simp [hiL E]
    · rw [mem_insert]
      simp [hv, hvL E v hv]
  have hq := q_pos hn
  -- the bound at `B`
  have hbound : ∀ O, Disjoint O B →
      (rk A q (loyal A B D) (D ∪ O) : ℤ) - q * #D ≤ (q - 1) * #O + 1 := by
    intro O hO
    have hOD' : Disjoint O D' := disjoint_of_subset_right h'.1 hO
    have h1 := rk_union_le (A := A') (q := q) (a := q - 1) O h'.rk_eq
      (fun c hc => h'.rk_of_win hw' (Finset.disjoint_left.1 hO hc)) hOD'
    by_cases hi' : i ∈ loyal A B D'
    · -- the two cores are the same
      have h2 : phi A' q B D' = phi A q B D' := by unfold phi; rw [hphi1 D' hi']
      have h3 : phi A' q B D = phi A q B D := by unfold phi; rw [hphi1 D hiN]
      have h4 := h.2.1 D' h'.1
      have h5 := h'.2.1 D h.1
      have h6 : D' ⊆ D := h.2.2 D' h'.1 (by linarith)
      have h7 : D ⊆ D' := h'.2.2 D h.1 (by linarith)
      have h8 : D' = D := Subset.antisymm h6 h7
      subst h8
      have h9 := rk_transfer (A := A) (A' := A') (q := q) (N := loyal A B D')
        (N' := loyal A' B D') (S := {i}) (Q := D' ∪ O) (Q' := D' ∪ O) (by
          intro v hv hvi
          rw [mem_singleton] at hvi
          exact ⟨(hvL D' v hvi).2 hv, fun c hc hcv => ⟨hc, by rwa [hAv v hvi]⟩⟩)
      rw [card_singleton] at h9
      zify at h9
      linarith
    · have h2 : phi A' q B D' = phi A q B D' + 1 := by
        unfold phi
        rw [hphi2 D' hi', card_insert_of_notMem hi']
        push_cast
        ring
      have h3 : phi A' q B D = phi A q B D := by unfold phi; rw [hphi1 D hiN]
      have h4 := h.2.1 D' h'.1
      have h5 := h'.2.1 D h.1
      by_cases h6 : phi A q B D' = phi A q B D
      · have h7 : D' ⊆ D := h.2.2 D' h'.1 h6
        have hsub : loyal A B D' ⊆ loyal A B D := fun v hv => by
          rw [mem_loyal] at hv ⊢
          exact hv.trans h7
        have h9 := rk_transfer (A := A) (A' := A') (q := q) (N := loyal A B D)
          (N' := loyal A' B D') (S := loyal A B D \ loyal A B D') (Q := D ∪ O)
          (Q' := D' ∪ O) (by
            intro v hv hvS
            have hv' : v ∈ loyal A B D' := by
              by_contra hcon
              exact hvS (mem_sdiff.2 ⟨hv, hcon⟩)
            have hvi : v ≠ i := fun h10 => hi' (h10 ▸ hv')
            refine ⟨(hvL D' v hvi).2 hv', fun c hc hcv => ⟨?_, by rwa [hAv v hvi]⟩⟩
            rcases mem_union.1 hc with h10 | h10
            · exact mem_union_left _ (mem_loyal.1 hv' (mem_inter.2 ⟨hcv, h.1 h10⟩))
            · exact mem_union_right _ h10)
        have h10 := card_sdiff_add_card_eq_card hsub
        unfold phi at h6
        zify at h9 h10
        linarith
      · -- then the core of `A` is a maximiser at `A'` too, inside the core of `A'`
        exfalso
        have h7 := lt_of_le_of_ne h4 h6
        have h8 : D ⊆ D' := h'.2.2 D h.1 (by omega)
        apply hi'
        rw [mem_loyal] at hiN ⊢
        exact hiN.trans h8
  -- the first exchange and the walk
  obtain ⟨D1, hD1⟩ := exists_core A q (insert u (B.erase x))
  obtain ⟨h1, S, h2, h3, h4⟩ := exchange h hu (mem_sdiff.2 ⟨hxB, hxD⟩) hf hD1
  have hux : x ≠ u := fun h5 => hu (h5 ▸ hxB)
  have hinv : Inv A q x (insert u (B.erase x)) D1 := by
    refine ⟨by simp [hux], by omega, fun O hO hxO => ?_⟩
    have h5 := h4 O hO
    have h6 := h.psi_neg h3 ⟨x, h2⟩
    have h7 := hbound (insert u (O.erase x)) (by
      rw [disjoint_insert_left]
      refine ⟨hu, ?_⟩
      rw [Finset.disjoint_left] at hO ⊢
      intro c hc hcB
      rw [mem_erase] at hc
      exact hO hc.2 (by simp [hc.1, hcB]))
    have h8 : #(insert u (O.erase x)) = #O := by
      have h9 : u ∉ O := fun h9 => Finset.disjoint_left.1 hO h9 (mem_insert_self _ _)
      rw [card_insert_of_notMem (by simp [h9]), card_erase_of_mem hxO]
      have := card_pos.2 ⟨x, hxO⟩
      omega
    rw [h8] at h7
    linarith
  obtain ⟨W, hW, hxW⟩ := walk (x := x) hn hr _ (insert u (B.erase x)) D1 rfl (by
      rw [card_insert_of_notMem (by simp [hu]), card_erase_of_mem hxB, hB.1]
      have := card_pos.2 ⟨x, hxB⟩
      have := hB.1
      omega) hD1 hinv
  exact hxW (hx W hW)

theorem addTo_insert (A : V → Finset C) (i : V) (x : C) (X : Finset C) :
    addTo A i (insert x X) = addTo (addTo A i X) i {x} := by
  funext v
  by_cases hv : v = i
  · subst hv
    rw [addTo_apply_self, addTo_apply_self, addTo_apply_self]
    ext c
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  · rw [addTo_apply_ne hv, addTo_apply_ne hv, addTo_apply_ne hv]

/-- If `X` is inside every winner of the rule v, then every winner after one voter adds `X` was a
winner before. -/
theorem ruleV_shrinks (hn : Fintype.card V < q * (k + 1))
    (hr : q ≤ 2 ∨ Fintype.card V + 5 ≤ 2 * k + 3 * q) (A : V → Finset C) (i : V) (X : Finset C)
    (hX : ∀ W ∈ ruleV k q A, X ⊆ W) :
    ∀ W ∈ ruleV k q (addTo A i X), W ∈ ruleV k q A := by
  induction X using Finset.induction_on with
  | empty =>
    intro W hW
    have : addTo A i ∅ = A := by
      funext v
      by_cases hv : v = i
      · subst hv; rw [addTo_apply_self, union_empty]
      · rw [addTo_apply_ne hv]
    rwa [this] at hW
  | insert x X _ ih =>
    intro W hW
    have h1 := ih fun W hW => (subset_insert x X).trans (hX W hW)
    rw [addTo_insert] at hW
    exact h1 W (shrinks_one hn hr (addTo A i X) i x
      (fun W hW => hX W (h1 W hW) (mem_insert_self x X)) W hW)

/-- The rule v satisfies the clause "all" for every set `X`, if `q ≤ 2` or `n ≤ 2k + 3q - 5`. -/
theorem ruleV_clauseAll (hn : Fintype.card V < q * (k + 1))
    (hr : q ≤ 2 ∨ Fintype.card V + 5 ≤ 2 * k + 3 * q) : ClauseAll (ruleV k q : Rule V C) :=
  fun A i X hX W hW => hX W (ruleV_shrinks hn hr A i X hX W hW)

/-- If `⌈n/k⌉ ≤ 2` or `n ≤ 2k + 3⌈n/k⌉ - 5`, the rule v is a rule with JR and both clauses. -/
theorem exists_rule_of_range [Fintype C] {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hm : k + 1 ≤ Fintype.card C)
    (hr : ⌈(Fintype.card V : ℚ) / k⌉₊ ≤ 2 ∨
      Fintype.card V + 5 ≤ 2 * k + 3 * ⌈(Fintype.card V : ℚ) / k⌉₊) :
    ∃ f : Rule V C, IsRule k f ∧ HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f ∧ ClauseAll f ∧
      ClauseSome f := by
  obtain ⟨h1, h2⟩ := ceil_facts hn hk
  have h3 : Fintype.card V < ⌈(Fintype.card V : ℚ) / k⌉₊ * (k + 1) := by rw [mul_add]; omega
  exact ⟨ruleV k ⌈(Fintype.card V : ℚ) / k⌉₊, ruleV_nonempty h3 hm, ruleV_JR h1,
    ruleV_clauseAll h3 hr, ruleV_clauseSome h3⟩

/-- For all `k ≥ 1`, all `n ≤ 2k + 4` and all `m > k` there is a rule with JR that satisfies both
clauses for every set `X`. -/
theorem exists_rule_n_le_2k_add_4 [Fintype C] {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hn4 : Fintype.card V ≤ 2 * k + 4) (hm : k + 1 ≤ Fintype.card C) :
    ∃ f : Rule V C, IsRule k f ∧ HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f ∧ ClauseAll f ∧
      ClauseSome f :=
  exists_rule_of_range hk hn hm (by omega)

/-- The size `k = 6`, `n = 19`. -/
theorem exists_rule_6_19 [Fintype C] (hn : Fintype.card V = 19) (hm : 7 ≤ Fintype.card C) :
    ∃ f : Rule V C, IsRule 6 f ∧ HasJR ⌈(Fintype.card V : ℚ) / 6⌉₊ f ∧ ClauseAll f ∧
      ClauseSome f := by
  have h : ⌈(Fintype.card V : ℚ) / (6 : ℕ)⌉₊ = 4 := by
    rw [hn, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have := exists_rule_of_range (V := V) (C := C) (k := 6) (by norm_num) (by omega) hm
    (by rw [h]; omega)
  exact_mod_cast this

end Shrink

#print axioms jr_iff_usual
#print axioms funded_iff_groups
#print axioms ruleV_nonempty
#print axioms ruleV_JR
#print axioms ruleV_clauseSome
#print axioms ruleV_anonymous
#print axioms ruleV_neutral
#print axioms ruleV_shrinks
#print axioms ruleV_clauseAll
#print axioms exists_rule_of_range
#print axioms exists_rule_n_le_2k_add_4
#print axioms exists_rule_6_19

end CU76
