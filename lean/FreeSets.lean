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


/-! ## Free sets (Section 5.1 of the paper)

`S` is blocked if some set `D` that is funded by the voters who miss `S` has `|S| + |D| ≥ k + 1`;
this is `|S| + ν(out(S)) ≥ k + 1`. A set is free if none of its subsets is blocked. The rule F
elects the free committees, the rule F* the committees that contain a maximal free set, and the
rule F⁺ the committees with JR that contain every candidate that is in all winners of F. -/

section FreeSets

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- `S` is blocked: a set `D` funded by the voters who approve nothing in `S` has
`|S| + |D| ≥ k + 1`. -/
def Blocked (k q : ℕ) (A : V → Finset C) (S : Finset C) : Prop :=
  ∃ D, k + 1 ≤ #S + #D ∧ Funded A q {v | Disjoint (A v) S} D

/-- `T` is free: no subset of `T` (the empty set and `T` included) is blocked. -/
def Free (k q : ℕ) (A : V → Finset C) (T : Finset C) : Prop :=
  ∀ S, S ⊆ T → ¬ Blocked k q A S

/-- The free-set rule F: the free sets with `k` members. -/
def ruleF (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ Free k q A W}

/-- The rule F*: the committees that contain an inclusion-maximal free set. -/
def ruleFstar (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ ∃ M, M ⊆ W ∧ Free k q A M ∧ ∀ T, Free k q A T → M ⊆ T → T = M}

/-- The rule F⁺: the committees that have JR and contain the intersection of the winners of F. -/
def ruleFplus (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ JR q A W ∧ ∀ c, (∀ W' ∈ ruleF k q A, c ∈ W') → c ∈ W}

variable {k q : ℕ} {A : V → Finset C}

theorem group_pos (hn : Fintype.card V < q * (k + 1)) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp at hn
  · exact h

/-- Merging (the text of `funded_inter` in `LockRule.lean`). -/
theorem funded_out_inter {S1 S2 D1 D2 : Finset C} (h1 : Funded A q {v | Disjoint (A v) S1} D1)
    (h2 : Funded A q {v | Disjoint (A v) S2} D2) :
    Funded A q {v | Disjoint (A v) (S1 ∩ S2)} (D1 ∪ (D2 ∩ S1)) := by
  refine (h1.merge (h2.mono subset_rfl inter_subset_left) ?_).mono ?_ subset_rfl
  · intro v hv
    exact Disjoint.mono_right inter_subset_right hv
  · rintro v (hv | hv)
    · exact Disjoint.mono_right inter_subset_left hv
    · exact Disjoint.mono_right inter_subset_right hv

/-- A set funded by voters who miss `S` is disjoint from `S`. -/
theorem funded_out_disjoint (hq : 1 ≤ q) {S D : Finset C}
    (h : Funded A q {v | Disjoint (A v) S} D) : Disjoint S D := by
  rw [Finset.disjoint_left]
  intro z hzS hzD
  have h1 := (h.mono subset_rfl (singleton_subset_iff.2 hzD)).card_le ∅ (by
    intro v hv d hd hdv
    rw [mem_singleton] at hd
    subst hd
    have hv' : Disjoint (A v) S := hv
    exact absurd hzS (Finset.disjoint_left.1 hv' hdv))
  rw [card_singleton, card_empty] at h1
  omega

theorem Free.mono {T T' : Finset C} (h : Free k q A T) (hs : T' ⊆ T) : Free k q A T' :=
  fun S hS => h S (hS.trans hs)

/-- A free set has at most `k` members. -/
theorem Free.card_le {T : Finset C} (h : Free k q A T) : #T ≤ k := by
  by_contra hcon
  exact h T subset_rfl ⟨∅, by rw [card_empty]; omega, funded_empty _⟩

/-- Lemma 5.1 (Extension): if `T` is free and `D` is funded by voters who miss `T`, then `T` and
`D` are disjoint and `T ∪ D` is free. -/
theorem free_union (hq : 1 ≤ q) {T D : Finset C} (hT : Free k q A T)
    (hD : Funded A q {v | Disjoint (A v) T} D) : Disjoint T D ∧ Free k q A (T ∪ D) := by
  have hTD := funded_out_disjoint hq hD
  refine ⟨hTD, ?_⟩
  rintro S hS ⟨Z, hZ, hF⟩
  have hSZ := funded_out_disjoint hq hF
  have hm := funded_out_inter hF hD
  refine hT (S ∩ T) inter_subset_right ⟨Z ∪ (D ∩ S), ?_, hm⟩
  have h1 : Disjoint Z (D ∩ S) := disjoint_of_subset_right inter_subset_right hSZ.symm
  rw [card_union_of_disjoint h1]
  have h2 : #S ≤ #(S ∩ T) + #(D ∩ S) := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_left hTD))]
    apply card_le_card
    intro x hx
    rcases mem_union.1 (hS hx) with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨hx, h⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
  omega

/-- Lemma 5.2, second part: a free committee has JR. -/
theorem free_jr {W : Finset C} (hW : Free k q A W) (hc : k ≤ #W) : JR q A W := by
  intro c
  by_contra hcon
  push Not at hcon
  refine hW W subset_rfl ⟨{c}, by rw [card_singleton]; omega, ?_⟩
  refine funded_singleton _ hcon fun v hv => ?_
  simp only [mem_filter, mem_univ, true_and] at hv
  exact ⟨hv.2, hv.1⟩

/-- Lemma 5.2, first part: a committee that contains a largest set funded by all voters is free.
So F has a winner at every profile. -/
theorem ruleF_nonempty [Fintype C] (hn : Fintype.card V < q * (k + 1))
    (hm : k ≤ Fintype.card C) (A : V → Finset C) : (ruleF k q A).Nonempty := by
  classical
  have hq := group_pos hn
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (univ.filter fun D : Finset C => Funded A q {v | Disjoint (A v) (∅ : Finset C)} D) Finset.card
    ⟨∅, mem_filter.2 ⟨mem_univ _, funded_empty _⟩⟩
  have hMf : Funded A q {v | Disjoint (A v) (∅ : Finset C)} M := (mem_filter.1 hM).2
  have hMk : #M ≤ k := by
    by_contra hcon
    have h1 := hMf.card_le_univ
    have h2 := Nat.mul_le_mul_left q (show k + 1 ≤ #M by omega)
    omega
  obtain ⟨W, hMW, _, hW⟩ := exists_subsuperset_card_eq (s := M) (t := univ) (n := k)
    (subset_univ M) hMk (by rw [card_univ]; exact hm)
  refine ⟨W, hW, ?_⟩
  rintro S hS ⟨Z, hZ, hF⟩
  have hSZ := funded_out_disjoint hq hF
  have hm' := funded_out_inter hF hMf
  rw [inter_empty] at hm'
  have h1 := hmax (Z ∪ (M ∩ S)) (mem_filter.2 ⟨mem_univ _, hm'⟩)
  rw [card_union_of_disjoint (disjoint_of_subset_right inter_subset_right hSZ.symm)] at h1
  have h2 : #S ≤ #(M ∩ S) + #(W \ M) := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left disjoint_sdiff)]
    apply card_le_card
    intro x hx
    by_cases hxM : x ∈ M
    · exact mem_union_left _ (mem_inter.2 ⟨hxM, hx⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hS hx, hxM⟩)
  have h3 : #(W \ M) + #M = #W := card_sdiff_add_card_eq_card hMW
  omega

/-- Lemma 5.3 for one candidate: a candidate that is in all winners of F can be added to every
free set. -/
theorem free_insert_of_forall (hq : 1 ≤ q) {T : Finset C} {x : C} (hT : Free k q A T)
    (hx : ∀ W ∈ ruleF k q A, x ∈ W) : Free k q A (insert x T) := by
  rintro S hS ⟨Z, hZ, hF⟩
  by_cases hxS : x ∈ S
  swap
  · exact hT S (fun y hy => (mem_insert.1 (hS hy)).resolve_left fun h => hxS (h ▸ hy))
      ⟨Z, hZ, hF⟩
  have hfree : Free k q A (S.erase x) := hT.mono fun y hy =>
    (mem_insert.1 (hS (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
  have hc1 := hfree.card_le
  have hc2 : #(S.erase x) + 1 = #S := card_erase_add_one hxS
  obtain ⟨Z', hZ', hcZ⟩ := exists_subset_card_eq (s := Z) (n := k + 1 - #S) (by omega)
  have hF' : Funded A q {v | Disjoint (A v) (S.erase x)} Z' :=
    hF.mono (fun v hv => Disjoint.mono_right (erase_subset x S) hv) hZ'
  obtain ⟨hd, hfr⟩ := free_union hq hfree hF'
  have hW : S.erase x ∪ Z' ∈ ruleF k q A :=
    ⟨by rw [card_union_of_disjoint hd]; omega, hfr⟩
  rcases mem_union.1 (hx _ hW) with h | h
  · exact notMem_erase x S h
  · exact Finset.disjoint_left.1 (funded_out_disjoint hq hF) hxS (hZ' h)

/-- Lemma 5.3: if `X` is inside all winners of F and `T` is free, then `T ∪ X` is free. -/
theorem free_union_of_forall (hq : 1 ≤ q) {T : Finset C} (hT : Free k q A T) (X : Finset C)
    (hX : ∀ W ∈ ruleF k q A, X ⊆ W) : Free k q A (T ∪ X) := by
  induction X using Finset.induction_on with
  | empty => rwa [union_empty]
  | insert x X _ ih =>
    have h1 := ih fun W hW => (subset_insert x X).trans (hX W hW)
    have h2 := free_insert_of_forall hq h1 fun W hW => hX W hW (mem_insert_self x X)
    rwa [union_insert]

/-- Theorem 5.4, first inclusion: a winner of F is a winner of F*. -/
theorem ruleF_subset_ruleFstar (A : V → Finset C) : ruleF k q A ⊆ ruleFstar k q A := by
  rintro W ⟨hc, hW⟩
  refine ⟨hc, W, subset_rfl, hW, fun T hT hWT => ?_⟩
  exact (eq_of_subset_of_card_le hWT (by rw [hc]; exact hT.card_le)).symm

/-- Theorem 5.4, second inclusion: a winner of F* is a winner of F⁺. In particular a maximal free
set contains every candidate that is in all winners of F. -/
theorem ruleFstar_subset_ruleFplus (hq : 1 ≤ q) (A : V → Finset C) :
    ruleFstar k q A ⊆ ruleFplus k q A := by
  rintro W ⟨hc, M, hMW, hM, hmax⟩
  refine ⟨hc, ?_, fun c hcI => ?_⟩
  · intro c
    by_contra hcon
    push Not at hcon
    have hf : Funded A q {v | Disjoint (A v) M} {c} := by
      refine funded_singleton _ hcon fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨Disjoint.mono_right hMW hv.2, hv.1⟩
    obtain ⟨hd, hfr⟩ := free_union hq hM hf
    have he := hmax _ hfr subset_union_left
    have hcM : c ∈ M := by
      rw [← he]
      exact mem_union_right _ (mem_singleton_self c)
    exact Finset.disjoint_left.1 hd hcM (mem_singleton_self c)
  · have he := hmax _ (free_insert_of_forall hq hM hcI) (subset_insert c M)
    have hcM : c ∈ M := by
      rw [← he]
      exact mem_insert_self c M
    exact hMW hcM

theorem ruleF_subset_ruleFplus (hq : 1 ≤ q) (A : V → Finset C) :
    ruleF k q A ⊆ ruleFplus k q A :=
  (ruleF_subset_ruleFstar A).trans (ruleFstar_subset_ruleFplus hq A)

/-- If `S` is disjoint from `X` and blocked, it is blocked after a voter has added `X`. -/
theorem blocked_addTo_of_disjoint {S X : Finset C} (hSX : Disjoint S X) (i : V)
    (h : Blocked k q A S) : Blocked k q (addTo A i X) S := by
  obtain ⟨Z, hZ, f, h1, h2⟩ := h
  refine ⟨Z, hZ, f, fun v d hv => ⟨?_, subset_addTo i X v (h1 v d hv).2⟩, h2⟩
  have h5 : Disjoint (A v) S := (h1 v d hv).1
  show Disjoint (addTo A i X v) S
  by_cases hvi : v = i
  · subst hvi
    rw [addTo_apply_self]
    exact disjoint_union_left.2 ⟨h5, hSX.symm⟩
  · rwa [addTo_apply_ne hvi]

/-- If `S` meets `X` and is blocked after a voter has added `X`, it was blocked before. -/
theorem blocked_of_addTo_of_not_disjoint {S X : Finset C} (hSX : ¬ Disjoint S X) (i : V)
    (h : Blocked k q (addTo A i X) S) : Blocked k q A S := by
  obtain ⟨Z, hZ, f, h1, h2⟩ := h
  refine ⟨Z, hZ, f, fun v d hv => ?_, h2⟩
  have h5 : Disjoint (addTo A i X v) S := (h1 v d hv).1
  have h6 : d ∈ addTo A i X v := (h1 v d hv).2
  have hvi : v ≠ i := by
    intro hvi
    rw [hvi, addTo_apply_self] at h5
    exact hSX (disjoint_union_left.1 h5).2.symm
  rw [addTo_apply_ne hvi] at h5 h6
  exact ⟨h5, h6⟩

/-- Theorem 5.4, clause "all": a rule between F and F⁺ satisfies the clause "all" for every set
`X`. More: if `X` is inside all winners of F, it is inside all winners of F after a voter has
added `X`. -/
theorem forall_ruleF_addTo (hq : 1 ≤ q) {A : V → Finset C} {X : Finset C}
    (hI : ∀ W ∈ ruleF k q A, X ⊆ W) (i : V) : ∀ W ∈ ruleF k q (addTo A i X), X ⊆ W := by
  intro W' hW'
  have hT : Free k q A (W' \ X) := by
    intro S hS hB
    exact hW'.2 S (hS.trans sdiff_subset)
      (blocked_addTo_of_disjoint (disjoint_of_subset_left hS sdiff_disjoint) i hB)
  have hTX := free_union_of_forall hq hT X hI
  have hfree : Free k q (addTo A i X) (W' \ X ∪ X) := by
    intro S hS hB
    by_cases hSX : Disjoint S X
    · refine hW'.2 S (fun x hx => ?_) hB
      rcases mem_union.1 (hS hx) with h | h
      · exact (mem_sdiff.1 h).1
      · exact absurd h (Finset.disjoint_left.1 hSX hx)
    · exact hTX S hS (blocked_of_addTo_of_not_disjoint hSX i hB)
  have hc := hfree.card_le
  rw [sdiff_union_self_eq_union] at hc
  have he : W' = W' ∪ X := eq_of_subset_of_card_le subset_union_left (by rw [hW'.1]; exact hc)
  intro x hx
  rw [he]
  exact mem_union_right _ hx

theorem between_clauseAll (hq : 1 ≤ q) {f : Rule V C} (h1 : ∀ A, ruleF k q A ⊆ f A)
    (h2 : ∀ A, f A ⊆ ruleFplus k q A) : ClauseAll f := by
  intro A i X hX W hW x hx
  exact (h2 _ hW).2.2 x fun W' hW' =>
    forall_ruleF_addTo hq (fun W'' hW'' => hX W'' (h1 A hW'')) i W' hW' hx

/-- Theorem 5.4: every rule `f` with `F(E) ⊆ f(E) ⊆ F⁺(E)` for all profiles `E` has non-empty
outputs of committees with `k` members, has JR for groups of `q` voters and satisfies the clause
"all" for every set `X`. Here `n < q (k + 1)` and `m ≥ k`. -/
theorem between_F_Fplus [Fintype C] (hn : Fintype.card V < q * (k + 1))
    (hm : k ≤ Fintype.card C) {f : Rule V C} (h1 : ∀ A, ruleF k q A ⊆ f A)
    (h2 : ∀ A, f A ⊆ ruleFplus k q A) : IsRule k f ∧ HasJR q f ∧ ClauseAll f :=
  ⟨fun A => ⟨(ruleF_nonempty hn hm A).mono (h1 A), fun _ hW => (h2 A hW).1⟩,
    fun A _ hW => (h2 A hW).2.1, between_clauseAll (group_pos hn) h1 h2⟩

/-- Theorem 5.4 for the group size `q = ⌈n/k⌉` of the paper. -/
theorem between_F_Fplus_ceil [Fintype C] {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hm : k ≤ Fintype.card C) {f : Rule V C}
    (h1 : ∀ A, ruleF k ⌈(Fintype.card V : ℚ) / k⌉₊ A ⊆ f A)
    (h2 : ∀ A, f A ⊆ ruleFplus k ⌈(Fintype.card V : ℚ) / k⌉₊ A) :
    IsRule k f ∧ HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f ∧ ClauseAll f := by
  obtain ⟨h3, h4⟩ := ceil_facts hn hk
  have h5 : Fintype.card V < ⌈(Fintype.card V : ℚ) / k⌉₊ * (k + 1) := by rw [mul_add]; omega
  exact between_F_Fplus h5 hm h1 h2

/-- The free-set rule F itself: non-empty outputs, JR and the clause "all" for every `X`. -/
theorem ruleF_isRule_JR_clauseAll [Fintype C] (hn : Fintype.card V < q * (k + 1))
    (hm : k ≤ Fintype.card C) :
    IsRule k (ruleF k q : Rule V C) ∧ HasJR q (ruleF k q : Rule V C) ∧
      ClauseAll (ruleF k q : Rule V C) :=
  between_F_Fplus hn hm (fun _ => subset_rfl) (fun A => ruleF_subset_ruleFplus (group_pos hn) A)

end FreeSets

#print axioms jr_iff_usual
#print axioms funded_iff_groups
#print axioms free_union
#print axioms free_jr
#print axioms ruleF_nonempty
#print axioms free_union_of_forall
#print axioms ruleF_subset_ruleFstar
#print axioms ruleFstar_subset_ruleFplus
#print axioms forall_ruleF_addTo
#print axioms between_clauseAll
#print axioms between_F_Fplus
#print axioms between_F_Fplus_ceil
#print axioms ruleF_isRule_JR_clauseAll

end CU76
