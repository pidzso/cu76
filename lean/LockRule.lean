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


/-! ## Pairs and locks -/

section Locks

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A pair `(S, D)`: disjoint sets with at least `k + 1` members together, `D` funded by the voters
who approve nothing in `S`. -/
def IsPair (k q : ℕ) (A : V → Finset C) (S D : Finset C) : Prop :=
  Disjoint S D ∧ k + 1 ≤ #S + #D ∧ Funded A q {v | Disjoint (A v) S} D

/-- A lock: a set `Y` with at most `k` members such that every `T` disjoint from `Y` with
`k + 1 - |Y|` members is the first set of a pair. -/
def JLock (k q : ℕ) (A : V → Finset C) (Y : Finset C) : Prop :=
  #Y ≤ k ∧ ∀ T, Disjoint T Y → #T + #Y = k + 1 → ∃ D, IsPair k q A T D

variable {k q : ℕ} {A : V → Finset C}

/-- No pair has an empty first set. -/
theorem no_pair_empty (hn : Fintype.card V < q * (k + 1)) (D : Finset C) :
    ¬ IsPair k q A ∅ D := by
  rintro ⟨_, h2, h3⟩
  have := h3.card_le_univ
  rw [card_empty, zero_add] at h2
  have := Nat.mul_le_mul_left q h2
  omega

/-- Merging of pairs. -/
theorem funded_inter {S1 S2 D1 D2 : Finset C} (h1 : Funded A q {v | Disjoint (A v) S1} D1)
    (h2 : Funded A q {v | Disjoint (A v) S2} D2) :
    Funded A q {v | Disjoint (A v) (S1 ∩ S2)} (D1 ∪ (D2 ∩ S1)) := by
  refine (h1.merge (h2.mono subset_rfl inter_subset_left) ?_).mono ?_ subset_rfl
  · intro v hv
    exact Disjoint.mono_right inter_subset_right hv
  · rintro v (hv | hv)
    · exact Disjoint.mono_right inter_subset_left hv
    · exact Disjoint.mono_right inter_subset_right hv

theorem jlock_empty : JLock k q A ∅ := by
  refine ⟨by simp, fun T _ hT => ⟨∅, by simp, ?_, funded_empty _⟩⟩
  simp at hT ⊢
  omega

/-- The union of two locks is a lock. -/
theorem lock_union (hn : Fintype.card V < q * (k + 1)) {Y1 Y2 : Finset C} (h1 : JLock k q A Y1)
    (h2 : JLock k q A Y2) : JLock k q A (Y1 ∪ Y2) := by
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  have e1 : #(Y1 \ Y2) + #Y2 = #(Y1 ∪ Y2) := card_sdiff_add_card Y1 Y2
  have e2 : #(Y2 \ Y1) + #Y1 = #(Y1 ∪ Y2) := by rw [union_comm]; exact card_sdiff_add_card Y2 Y1
  have hle : #(Y1 ∪ Y2) ≤ k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T2, hT2, hc2⟩ := exists_subset_card_eq (s := Y1 \ Y2) (n := k + 1 - #Y2) (by omega)
    have hd2 : Disjoint T2 Y2 := disjoint_of_subset_left hT2 sdiff_disjoint
    have hs2 : T2 ⊆ Y1 := hT2.trans sdiff_subset
    obtain ⟨D2, p1, p2, p3⟩ := h2 T2 hd2 (by omega)
    have h3 : #(D2 ∩ Y1) + #T2 ≤ #Y1 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left p1.symm)]
      exact card_le_card (union_subset inter_subset_right hs2)
    have h4 : #(D2 \ Y1) + #(D2 ∩ Y1) = #D2 := card_sdiff_add_card_inter D2 Y1
    obtain ⟨T1, hT1, hc1⟩ := exists_subset_card_eq (s := D2 \ Y1) (n := k + 1 - #Y1) (by omega)
    have hd1 : Disjoint T1 Y1 := disjoint_of_subset_left hT1 sdiff_disjoint
    have hs1 : T1 ⊆ D2 := hT1.trans sdiff_subset
    obtain ⟨D1, r1, r2, r3⟩ := h1 T1 hd1 (by omega)
    have hm := funded_inter r3 p3
    have he : T1 ∩ T2 = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hs1 p1.symm)
    rw [he, inter_eq_right.2 hs1] at hm
    refine no_pair_empty hn (D1 ∪ T1) ⟨disjoint_empty_left _, ?_, hm⟩
    rw [card_union_of_disjoint r1.symm]
    simp
    omega
  refine ⟨hle, fun T hT hcT => ?_⟩
  rw [disjoint_union_right] at hT
  have hTA : Disjoint T (Y1 \ Y2) := disjoint_of_subset_right sdiff_subset hT.1
  obtain ⟨D2, p1, p2, p3⟩ := h2 (T ∪ Y1 \ Y2)
    (disjoint_union_left.2 ⟨hT.2, sdiff_disjoint⟩) (by rw [card_union_of_disjoint hTA]; omega)
  rw [card_union_of_disjoint hTA] at p2
  rw [disjoint_union_left] at p1
  have h3 : #(D2 ∩ Y1) + #(Y1 \ Y2) ≤ #Y1 := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left p1.2.symm)]
    exact card_le_card (union_subset inter_subset_right sdiff_subset)
  have h4 : #(D2 \ Y1) + #(D2 ∩ Y1) = #D2 := card_sdiff_add_card_inter D2 Y1
  obtain ⟨R, hR, hcR⟩ := exists_subset_card_eq (s := D2 \ Y1) (n := #(Y2 \ Y1)) (by omega)
  have hRD : R ⊆ D2 := hR.trans sdiff_subset
  have hTR : Disjoint T R := disjoint_of_subset_right hRD p1.1
  obtain ⟨D1, r1, r2, r3⟩ := h1 (T ∪ R)
    (disjoint_union_left.2 ⟨hT.1, disjoint_of_subset_left hR sdiff_disjoint⟩)
    (by rw [card_union_of_disjoint hTR]; omega)
  rw [card_union_of_disjoint hTR] at r2
  have hm := funded_inter r3 p3
  have he : (T ∪ R) ∩ (T ∪ Y1 \ Y2) = T := by
    rw [← union_inter_distrib_left,
      disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hRD p1.2.symm), union_empty]
  rw [he] at hm
  rw [disjoint_union_left] at r1
  refine ⟨D1 ∪ R, disjoint_union_right.2 ⟨r1.1, hTR⟩, ?_, hm.mono subset_rfl ?_⟩
  · rw [card_union_of_disjoint r1.2.symm]
    omega
  · exact union_subset_union_right (subset_inter hRD subset_union_right)

variable [Fintype C]

open Classical in
/-- The union of all locks. -/
noncomputable def largestLock (k q : ℕ) (A : V → Finset C) : Finset C :=
  ({Y | JLock k q A Y} : Finset (Finset C)).sup id

theorem lock_subset_largest {Y : Finset C} (h : JLock k q A Y) : Y ⊆ largestLock k q A := by
  classical
  unfold largestLock
  exact le_sup (f := id) (by simpa using h)

/-- The union of all locks is itself a lock, so it is the largest one. -/
theorem largest_lock (hn : Fintype.card V < q * (k + 1)) (A : V → Finset C) :
    JLock k q A (largestLock k q A) ∧ ∀ Y, JLock k q A Y → Y ⊆ largestLock k q A := by
  classical
  refine ⟨?_, fun Y => lock_subset_largest⟩
  unfold largestLock
  apply sup_induction (p := fun Y => JLock k q A Y)
  · exact jlock_empty
  · intro Y1 h1 Y2 h2
    exact lock_union hn h1 h2
  · intro Y hY
    simpa using hY

end Locks

/-! ## The rule J -/

section RuleJ

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]

/-- The rule J: the committees with `k` members that have JR for groups of `q` voters and contain
the largest lock. -/
noncomputable def ruleJ (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ JR q A W ∧ largestLock k q A ⊆ W}

variable {k q : ℕ} {A : V → Finset C}

theorem q_pos (hn : Fintype.card V < q * (k + 1)) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp at hn
  · exact h

/-- A lock together with a set that is not the first set of a pair has JR. -/
theorem jr_of_not_pair (hn : Fintype.card V < q * (k + 1)) {Y T : Finset C} (hY : JLock k q A Y)
    (hT : Disjoint T Y) (hc : #T + #Y = k) (hp : ∀ D, ¬ IsPair k q A T D) : JR q A (T ∪ Y) := by
  intro c
  by_contra hcon
  push Not at hcon
  have hq := q_pos hn
  obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hq hcon)
  simp only [mem_filter, mem_univ, true_and] at hv
  have hcW : c ∉ T ∪ Y := Finset.disjoint_left.1 hv.2 hv.1
  have hcT : c ∉ T := fun h => hcW (mem_union_left _ h)
  have hcY : c ∉ Y := fun h => hcW (mem_union_right _ h)
  obtain ⟨D, d1, d2, d3⟩ := hY.2 (insert c T) (disjoint_insert_left.2 ⟨hcY, hT⟩)
    (by rw [card_insert_of_notMem hcT]; omega)
  have hf : Funded A q {v | Disjoint (A v) (T ∪ Y)} {c} := by
    refine funded_singleton _ hcon fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    exact ⟨hv.2, hv.1⟩
  have hm := funded_inter d3 hf
  rw [disjoint_insert_left] at d1
  rw [card_insert_of_notMem hcT] at d2
  refine hp (D ∪ {c}) ⟨disjoint_union_right.2 ⟨d1.2, disjoint_singleton_right.2 hcT⟩, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_singleton_right.2 d1.1), card_singleton]
    omega
  · refine hm.mono ?_ ?_
    · intro v hv
      exact Disjoint.mono_right (subset_inter (subset_insert c T) subset_union_left) hv
    · exact union_subset_union_right
        (subset_inter subset_rfl (singleton_subset_iff.2 (mem_insert_self c T)))

/-- Every candidate outside the largest lock is missing from some winner. -/
theorem exists_winner_without (hn : Fintype.card V < q * (k + 1)) (A : V → Finset C) {z : C}
    (hz : z ∉ largestLock k q A) : ∃ W ∈ ruleJ k q A, z ∉ W := by
  have hL := (largest_lock hn A).1
  rcases Nat.lt_or_ge #(largestLock k q A) k with hlt | hge
  · have hnl : ¬ JLock k q A (insert z (largestLock k q A)) := fun h =>
      hz (lock_subset_largest h (mem_insert_self _ _))
    have h1 : ∃ T, Disjoint T (insert z (largestLock k q A)) ∧
        #T + #(insert z (largestLock k q A)) = k + 1 ∧ ∀ D, ¬ IsPair k q A T D := by
      by_contra hcon
      push Not at hcon
      exact hnl ⟨by rw [card_insert_of_notMem hz]; omega, hcon⟩
    obtain ⟨T, t1, t2, t3⟩ := h1
    rw [disjoint_insert_right] at t1
    rw [card_insert_of_notMem hz] at t2
    refine ⟨T ∪ largestLock k q A, ⟨?_, jr_of_not_pair hn hL t1.2 (by omega) t3,
      subset_union_right⟩, ?_⟩
    · rw [card_union_of_disjoint t1.2]; omega
    · simp [t1.1, hz]
  · have hk := hL.1
    refine ⟨largestLock k q A, ⟨by omega, ?_, subset_rfl⟩, hz⟩
    have := jr_of_not_pair hn hL (T := ∅) (disjoint_empty_left _) (by simp; omega)
      (no_pair_empty hn)
    simpa using this

/-- The rule J has non-empty outputs, all of them committees with `k` members. -/
theorem ruleJ_nonempty (hn : Fintype.card V < q * (k + 1)) (hm : k + 1 ≤ Fintype.card C) :
    IsRule k (ruleJ k q : Rule V C) := by
  intro A
  refine ⟨?_, fun W hW => hW.1⟩
  have h1 := (largest_lock hn A).1.1
  obtain ⟨z, hz⟩ : ∃ z, z ∉ largestLock k q A := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_iff_forall.2 hcon, card_univ] at h1
    omega
  obtain ⟨W, hW, _⟩ := exists_winner_without hn A hz
  exact ⟨W, hW⟩

/-- Every winner of the rule J has JR for groups of `q` voters. -/
theorem ruleJ_JR : HasJR q (ruleJ k q : Rule V C) := fun _ _ hW => hW.2.1

/-- The intersection of the winners of the rule J is exactly the largest lock. -/
theorem ruleJ_inter (hn : Fintype.card V < q * (k + 1)) (A : V → Finset C) (c : C) :
    (∀ W ∈ ruleJ k q A, c ∈ W) ↔ c ∈ largestLock k q A := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨W, hW, hcW⟩ := exists_winner_without hn A hc
    exact hcW (h W hW)
  · intro h W hW
    exact hW.2.2 h

/-- A lock stays a lock when a voter adds members of it. -/
theorem jlock_addTo {Y X : Finset C} (hY : JLock k q A Y) (hX : X ⊆ Y) (i : V) :
    JLock k q (addTo A i X) Y := by
  refine ⟨hY.1, fun T hT hc => ?_⟩
  obtain ⟨D, h1, h2, f, h3, h4⟩ := hY.2 T hT hc
  refine ⟨D, h1, h2, f, fun v d hv => ⟨?_, subset_addTo i X v (h3 v d hv).2⟩, h4⟩
  have h5 := (h3 v d hv).1
  simp only [Set.mem_ofPred_eq] at h5 ⊢
  by_cases h : v = i
  · subst h
    rw [addTo_apply_self]
    exact disjoint_union_left.2 ⟨h5, disjoint_of_subset_left hX hT.symm⟩
  · rwa [addTo_apply_ne h]

/-- The rule J satisfies the clause "all" for every set `X`. -/
theorem ruleJ_clauseAll (hn : Fintype.card V < q * (k + 1)) :
    ClauseAll (ruleJ k q : Rule V C) := by
  intro A i X hX W hW
  have h1 : X ⊆ largestLock k q A := fun c hc => (ruleJ_inter hn A c).1 fun W hW => hX W hW hc
  exact h1.trans ((lock_subset_largest (jlock_addTo (largest_lock hn A).1 h1 i)).trans hW.2.2)

/-! ### Anonymity and neutrality -/

theorem JLock.comp_perm {Y : Finset C} (h : JLock k q A Y) (σ : Equiv.Perm V) :
    JLock k q (A ∘ σ) Y := by
  refine ⟨h.1, fun T hT hc => ?_⟩
  obtain ⟨D, h1, h2, h3⟩ := h.2 T hT hc
  exact ⟨D, h1, h2, h3.comp_perm σ⟩

theorem jlock_comp_perm (σ : Equiv.Perm V) (Y : Finset C) :
    JLock k q (A ∘ σ) Y ↔ JLock k q A Y := by
  refine ⟨fun h => ?_, fun h => h.comp_perm σ⟩
  have := h.comp_perm σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-- The rule J is anonymous: a permutation of the voters does not change the winners. -/
theorem ruleJ_anonymous (σ : Equiv.Perm V) (A : V → Finset C) :
    ruleJ k q (A ∘ σ) = ruleJ k q A := by
  classical
  have h1 : largestLock k q (A ∘ σ) = largestLock k q A := by
    unfold largestLock
    simp only [jlock_comp_perm]
  have h2 : ∀ W, JR q (A ∘ σ) W ↔ JR q A W := by
    intro W
    refine forall_congr' fun c => ?_
    have : #{v | c ∈ (A ∘ σ) v ∧ Disjoint ((A ∘ σ) v) W} = #{v | c ∈ A v ∧ Disjoint (A v) W} := by
      apply card_bij (fun v _ => σ v)
      · intro v hv; simpa using hv
      · intro a _ b _ h; exact σ.injective h
      · intro v hv; exact ⟨σ.symm v, by simpa using hv, by simp⟩
    rw [this]
  ext W
  simp only [ruleJ, Set.mem_ofPred_eq, h1, h2]

theorem JLock.rename {Y : Finset C} (h : JLock k q A Y) (π : Equiv.Perm C) :
    JLock k q (rename π A) (Y.map π.toEmbedding) := by
  refine ⟨by simpa using h.1, fun T hT hc => ?_⟩
  obtain ⟨D, h1, h2, h3⟩ := h.2 (T.map π.symm.toEmbedding)
    ((disjoint_map_symm π Y T).1 hT.symm).symm (by simpa using hc)
  refine ⟨D.map π.toEmbedding, ((disjoint_map_symm π D T).2 h1.symm).symm, by simpa using h2,
    (h3.rename π).mono ?_ subset_rfl⟩
  intro v hv
  exact (disjoint_map_symm π _ _).2 hv

theorem jlock_rename (π : Equiv.Perm C) (Y : Finset C) :
    JLock k q (rename π A) (Y.map π.toEmbedding) ↔ JLock k q A Y := by
  refine ⟨fun h => ?_, fun h => h.rename π⟩
  have h2 := h.rename π.symm
  rw [rename_symm] at h2
  convert h2
  ext c
  simp

/-- The rule J is neutral: renaming the candidates renames the winners. -/
theorem ruleJ_neutral (π : Equiv.Perm C) (A : V → Finset C) (W : Finset C) :
    W.map π.toEmbedding ∈ ruleJ k q (rename π A) ↔ W ∈ ruleJ k q A := by
  classical
  have h1 : ∀ c, π c ∈ largestLock k q (rename π A) ↔ c ∈ largestLock k q A := by
    intro c
    unfold largestLock
    simp only [mem_sup, mem_filter, mem_univ, true_and, id]
    constructor
    · rintro ⟨Y, hY, hc⟩
      refine ⟨Y.map π.symm.toEmbedding, (jlock_rename π _).1 ?_, by simpa using hc⟩
      convert hY
      ext c
      simp
    · rintro ⟨Y, hY, hc⟩
      exact ⟨Y.map π.toEmbedding, (jlock_rename π Y).2 hY, by simpa using hc⟩
  have h2 : JR q (rename π A) (W.map π.toEmbedding) ↔ JR q A W := by
    unfold JR
    rw [← π.forall_congr_right]
    refine forall_congr' fun c => ?_
    simp only [rename, mem_map_equiv, Equiv.symm_apply_apply, disjoint_map]
  have h3 : largestLock k q (rename π A) ⊆ W.map π.toEmbedding ↔ largestLock k q A ⊆ W := by
    constructor
    · intro h c hc
      simpa using h ((h1 c).2 hc)
    · intro h c hc
      rw [mem_map_equiv]
      exact h ((h1 _).1 (by simpa using hc))
  simp only [ruleJ, Set.mem_ofPred_eq, h2, h3, card_map]

end RuleJ

/-! ## At most two candidates are left out: the clause "some" for the rule J -/

section Losers

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]
variable {k q : ℕ} {A : V → Finset C}

/-- A committee with JR keeps it when a voter adds members of the committee. -/
theorem jr_addTo {W X : Finset C} (h : JR q A W) (hX : X ⊆ W) (i : V) :
    JR q (addTo A i X) W := by
  intro c
  refine (card_le_card fun v hv => ?_).trans_lt (h c)
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  by_cases hi : v = i
  · subst hi
    rw [addTo_apply_self, disjoint_union_left, mem_union] at hv
    refine ⟨hv.1.resolve_right fun hc => ?_, hv.2.1⟩
    exact Finset.disjoint_left.1 hv.2.2 hc (hX hc)
  · rwa [addTo_apply_ne hi] at hv

/-- If the clause "some" fails for the rule J, then some `T` disjoint from the new lock and from `X`
is the first set of a pair after the change. -/
theorem exists_pair_disjoint {i : V} {X W : Finset C} (hn : Fintype.card V < q * (k + 1))
    (hW : W ∈ ruleJ k q A) (hXW : X ⊆ W) (hno : ∀ W ∈ ruleJ k q (addTo A i X), ¬ X ⊆ W) :
    ∃ T D, Disjoint T (largestLock k q (addTo A i X)) ∧
      #T + #(largestLock k q (addTo A i X)) = k + 1 ∧ Disjoint T X ∧
      IsPair k q (addTo A i X) T D := by
  by_contra hcon
  push Not at hcon
  have hL := (largest_lock hn (addTo A i X)).1
  refine hno W ⟨hW.1, jr_addTo hW.2.1 hXW i, ?_⟩ hXW
  refine (lock_subset_largest ⟨hL.1, fun T hT hc => ?_⟩).trans hW.2.2
  obtain ⟨D, h1, h2, f, h3, h4⟩ := hL.2 T hT hc
  have hTX := fun h => hcon T D hT hc h ⟨h1, h2, f, h3, h4⟩
  refine ⟨D, h1, h2, f, fun v d hv => ?_, h4⟩
  have h5 := h3 v d hv
  by_cases hi : v = i
  · subst hi
    exfalso
    apply hTX
    have h6 := h5.1
    rw [Set.mem_ofPred_eq, addTo_apply_self] at h6
    exact (disjoint_union_left.1 h6).2.symm
  · rw [Set.mem_ofPred_eq, addTo_apply_ne hi] at h5
    exact h5

/-- One candidate is left out (`|C| = k + 1`): the rule J satisfies the clause "some". -/
theorem ruleJ_one_loser (hn : Fintype.card V < q * (k + 1)) (hm : Fintype.card C = k + 1) :
    ClauseSome (ruleJ k q : Rule V C) := by
  rintro A i X ⟨W, hW, hXW⟩
  by_contra hno
  push Not at hno
  obtain ⟨T, D, h1, h2, h3, -⟩ := exists_pair_disjoint hn hW hXW hno
  have hu : T ∪ largestLock k q (addTo A i X) = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint h1, hm, h2]
  obtain ⟨W', hW'⟩ := (ruleJ_nonempty hn (by omega) (addTo A i X)).1
  refine hno W' hW' fun c hc => hW'.2.2 ?_
  have : c ∈ T ∪ largestLock k q (addTo A i X) := by rw [hu]; exact mem_univ c
  exact (mem_union.1 this).resolve_left fun h => Finset.disjoint_left.1 h3 h hc

/-- If every two members of `T` have `q` voters who approve one of them and nothing else, then
all members of `T` but one are funded by voters whose ballots are inside `T`. -/
theorem funded_all_but_one (hq : 1 ≤ q) {T : Finset C}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ d, q ≤ #{v | d ∈ A v ∧ A v ⊆ {a, b}}) (hT : T.Nonempty) :
    ∃ e ∈ T, Funded A q {v | A v ⊆ T} (T.erase e) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases Nat.lt_or_ge 1 #T with hc | hc
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hc
      obtain ⟨d, hd⟩ := h a ha b hb hab
      have habT : ({a, b} : Finset C) ⊆ T := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hq hd)
      simp only [mem_filter, mem_univ, true_and] at hv
      have hdT : d ∈ T := habT (hv.2 hv.1)
      have hne : (T.erase d).Nonempty := by
        rw [← card_pos, card_erase_of_mem hdT]; omega
      obtain ⟨e, he, hf⟩ := ih (T.erase d) (erase_ssubset hdT)
        (fun a ha b hb => h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) hne
      refine ⟨e, mem_of_mem_erase he, ?_⟩
      have hs : Funded A q {v | A v ⊆ T} {d} := by
        refine funded_singleton _ hd fun v hv => ?_
        simp only [mem_filter, mem_univ, true_and] at hv
        exact ⟨hv.2.trans habT, hv.1⟩
      refine (hf.merge hs ?_).mono ?_ ?_
      · intro v hv
        rw [disjoint_singleton_right]
        exact fun hd => notMem_erase d T (hv hd)
      · rintro v (hv | hv)
        · exact Subset.trans hv (erase_subset d T)
        · exact hv
      · intro x hx
        rw [mem_erase] at hx
        simp only [mem_union, mem_erase, mem_singleton]
        by_cases hxd : x = d
        · exact Or.inr hxd
        · exact Or.inl ⟨hx.1, hxd, hx.2⟩
    · obtain ⟨e, he⟩ := hT
      refine ⟨e, he, ?_⟩
      have : T.erase e = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem he]; omega
      rw [this]
      exact funded_empty _

/-- Two candidates are left out (`|C| = k + 2`) and `n ≤ q k`: the rule J satisfies the clause
"some". -/
theorem ruleJ_two_losers (hq : 1 ≤ q) (hn : Fintype.card V ≤ q * k)
    (hm : Fintype.card C = k + 2) : ClauseSome (ruleJ k q : Rule V C) := by
  have hn' : Fintype.card V < q * (k + 1) := by rw [mul_add]; omega
  rintro A i X ⟨W, hW, hXW⟩
  by_contra hno
  push Not at hno
  obtain ⟨T, D, h1, h2, h3, -⟩ := exists_pair_disjoint hn' hW hXW hno
  have hL := (largest_lock hn' (addTo A i X)).1
  set F := addTo A i X with hF
  set Y := largestLock k q F with hY
  obtain ⟨W', hW'⟩ := (ruleJ_nonempty hn' (by omega : k + 1 ≤ Fintype.card C) F).1
  obtain ⟨c, hcX, hcY⟩ : ∃ c ∈ X, c ∉ Y := by
    by_contra hcon
    push Not at hcon
    exact hno W' hW' fun c hc => hW'.2.2 (hcon c hc)
  have hcT : c ∉ T := fun h => Finset.disjoint_left.1 h3 h hcX
  -- the only candidate outside `T` and `Y` is `c`
  have hu : insert c (T ∪ Y) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem (by simp [hcT, hcY]), card_union_of_disjoint h1, hm, h2]
  have hcover : ∀ x, x = c ∨ x ∈ T ∨ x ∈ Y := by
    intro x
    have : x ∈ insert c (T ∪ Y) := by rw [hu]; exact mem_univ x
    simpa using this
  have hi : ∀ v, c ∉ F v → v ≠ i := by
    rintro v hv rfl
    apply hv
    rw [hF, addTo_apply_self]
    exact mem_union_right _ hcX
  -- committees that miss two members of `T` have no JR
  have hpairs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ d, q ≤ #{v | d ∈ F v ∧ F v ⊆ {a, b}} := by
    intro a ha b hb hab
    by_contra hcon
    push Not at hcon
    have hsub : ∀ S : Finset C, Disjoint T S → S ⊆ univ \ {a, b} := by
      intro S hS x hx
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.1 hS ha (h ▸ hx),
        fun h => Finset.disjoint_left.1 hS hb (h ▸ hx)⟩
    refine hno (univ \ {a, b}) ⟨?_, fun d => ?_, hsub Y h1⟩ (hsub X h3)
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, hm, card_pair hab]
      omega
    · refine (card_le_card fun v hv => ?_).trans_lt (hcon d)
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      refine ⟨hv.1, fun x hx => ?_⟩
      by_contra hxab
      exact Finset.disjoint_left.1 hv.2 hx (by simpa using hxab)
  have hTne : T.Nonempty := by
    rw [← card_pos]
    have := hL.1
    omega
  obtain ⟨e, he, hfe⟩ := funded_all_but_one hq hpairs hTne
  have heY : e ∉ Y := Finset.disjoint_left.1 h1 he
  have hec : c ∉ T.erase e := fun h => hcT (mem_of_mem_erase h)
  obtain ⟨D', d1, d2, d3⟩ := hL.2 (insert c (T.erase e))
    (disjoint_insert_left.2 ⟨hcY, disjoint_of_subset_left (erase_subset e T) h1⟩)
    (by
      rw [card_insert_of_notMem hec, card_erase_of_mem he]
      have := card_pos.2 hTne
      omega)
  rw [card_insert_of_notMem hec, card_erase_of_mem he] at d2
  rw [disjoint_insert_left] at d1
  have hfin := d3.merge hfe fun v hv => Disjoint.mono_right (subset_insert c (T.erase e)) hv
  have h9 := hfin.card_le (univ.erase i) (by
    rintro v (hv | hv) _ _ _
    · refine mem_erase.2 ⟨hi v fun hc => ?_, mem_univ v⟩
      exact Finset.disjoint_left.1 hv hc (mem_insert_self c _)
    · exact mem_erase.2 ⟨hi v fun hc => hcT (hv hc), mem_univ v⟩)
  rw [card_union_of_disjoint d1.2.symm, card_erase_of_mem he, card_erase_of_mem (mem_univ i),
    card_univ] at h9
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  have h10 := card_pos.2 hTne
  have h11 : k ≤ #D' + (#T - 1) := by omega
  have := Nat.mul_le_mul_left q h11
  omega

/-- For `m ≤ k + 2` candidates (`m > k`) a rule with JR that satisfies both clauses for every set
`X` exists for all committee sizes and numbers of voters. -/
theorem exists_rule_two_losers {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hm : k + 1 ≤ Fintype.card C) (hm2 : Fintype.card C ≤ k + 2) :
    ∃ f : Rule V C, IsRule k f ∧ HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f ∧ ClauseAll f ∧
      ClauseSome f := by
  obtain ⟨h1, h2⟩ := ceil_facts hn hk
  have h3 : Fintype.card V < ⌈(Fintype.card V : ℚ) / k⌉₊ * (k + 1) := by rw [mul_add]; omega
  refine ⟨ruleJ k ⌈(Fintype.card V : ℚ) / k⌉₊, ruleJ_nonempty h3 hm, ruleJ_JR,
    ruleJ_clauseAll h3, ?_⟩
  rcases (by omega : Fintype.card C = k + 1 ∨ Fintype.card C = k + 2) with h | h
  · exact ruleJ_one_loser h3 h
  · exact ruleJ_two_losers h1 h2 h

end Losers

#print axioms jr_iff_usual
#print axioms funded_iff_groups
#print axioms lock_union
#print axioms largest_lock
#print axioms ruleJ_nonempty
#print axioms ruleJ_JR
#print axioms ruleJ_clauseAll
#print axioms ruleJ_inter
#print axioms ruleJ_anonymous
#print axioms ruleJ_neutral
#print axioms ruleJ_one_loser
#print axioms ruleJ_two_losers
#print axioms exists_rule_two_losers

end CU76
