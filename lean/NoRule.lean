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

/-! ## The family of profiles

`k = M + 4`, `q = p + 2`. Candidates: `v, y, z, r, s`, then `h j` and `e j` for `j : Fin (M + 1)`;
every other candidate has no supporter. -/

section Family

/-- The names of the `2k - 1` candidates of the family. -/
abbrev Cd (M : ℕ) := Fin 5 ⊕ Fin (M + 1) ⊕ Fin (M + 1)

/-- The names of the `3q + 2k - 3` voters of the family; the other voters have empty ballots. -/
abbrev Vt (p M : ℕ) :=
  Fin p ⊕ Fin (p + 1) ⊕ Fin (p + 1) ⊕ Fin (M + 1) ⊕ Fin (M + 1) ⊕ Fin 7

variable {p M : ℕ}

abbrev cv : Cd M := Sum.inl 0
abbrev cy : Cd M := Sum.inl 1
abbrev cz : Cd M := Sum.inl 2
abbrev cr : Cd M := Sum.inl 3
abbrev cs : Cd M := Sum.inl 4
abbrev ch (j : Fin (M + 1)) : Cd M := Sum.inr (Sum.inl j)
abbrev ce (j : Fin (M + 1)) : Cd M := Sum.inr (Sum.inr j)

/-- The special voters. -/
abbrev sp (j : Fin 7) : Vt p M := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))

/-- The ballots: `q - 2` ballots `{v}`, `q - 1` ballots `{y}`, `q - 1` ballots `{z}`, the ballots
`{h j, v, e j}` and `{h j, v, e (j+1)}` (cyclically), three ballots given as parameters, and
`{s,v}`, `{s,v,e 0}`, `{r,v}`, `{r,v}`. -/
def bal (b1 b2 b3 : Finset (Cd M)) : Vt p M → Finset (Cd M)
  | Sum.inl _ => {cv}
  | Sum.inr (Sum.inl _) => {cy}
  | Sum.inr (Sum.inr (Sum.inl _)) => {cz}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => {ch j, cv, ce j}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => {ch j, cv, ce (j + 1)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) =>
      ![b1, b2, b3, {cs, cv}, {cs, cv, ce 0}, {cr, cv}, {cr, cv}] j

/-- The set `{v, y, z}`. -/
abbrev setY (M : ℕ) : Finset (Cd M) := {cv, cy, cz}

/-- The added set: `v`, `s` and all `h j`. -/
abbrev setX (M : ℕ) : Finset (Cd M) := {cv, cs} ∪ univ.image ch

theorem card_setX : #(setX M) = M + 3 := by
  rw [card_union_of_disjoint, card_image_of_injective]
  · simp; omega
  · intro a b h; simpa using h
  · simp [Finset.disjoint_left]

theorem card_vt (P : Vt p M → Prop) [DecidablePred P] : #{t | P t} =
    ∑ j, (if P (Sum.inl j) then 1 else 0) + ∑ j, (if P (Sum.inr (Sum.inl j)) then 1 else 0) +
    ∑ j, (if P (Sum.inr (Sum.inr (Sum.inl j))) then 1 else 0) +
    ∑ j, (if P (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) then 1 else 0) +
    ∑ j, (if P (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) then 1 else 0) +
    ((if P (sp 0) then 1 else 0) + (if P (sp 1) then 1 else 0) + (if P (sp 2) then 1 else 0) +
      (if P (sp 3) then 1 else 0) + (if P (sp 4) then 1 else 0) + (if P (sp 5) then 1 else 0) +
      (if P (sp 6) then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_seven]
  ring

/-! ### Counting on the cycle -/

theorem cycle_const {Q : Fin (M + 1) → Prop} (h : ∀ j, Q j → Q (j + 1)) (h0 : Q 0) : ∀ j, Q j := by
  intro j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have := h _ ih
    rwa [Fin.coeSucc_eq_succ] at this

theorem sum_shift (f : Fin (M + 1) → ℕ) : ∑ j, f (j + 1) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (M + 1))) f

/-- If at most `k - 2` of the candidates `r, s, h j, e j` are taken, then two of the ballots that
contain `v` are free of them. -/
theorem two_free (r s : Prop) (P Q : Fin (M + 1) → Prop) [Decidable r] [Decidable s]
    [DecidablePred P] [DecidablePred Q]
    (h : (if r then 1 else 0) + (if s then 1 else 0) + ∑ j, (if P j then 1 else 0) +
      ∑ j, (if Q j then 1 else 0) ≤ M + 2) :
    2 ≤ (if ¬ s ∧ ∀ j, ¬ P j then 1 else 0) + (if ¬ s then 1 else 0) +
      (if ¬ s ∧ ¬ Q 0 then 1 else 0) + (if ¬ r then 1 else 0) + (if ¬ r then 1 else 0) +
      ∑ j, (if ¬ P j ∧ ¬ Q j then 1 else 0) + ∑ j, (if ¬ P j ∧ ¬ Q (j + 1) then 1 else 0) := by
  by_cases hr : r
  swap
  · simp only [hr, not_false_eq_true, ite_true]; omega
  have e1 : ∀ (R : Fin (M + 1) → Prop) [DecidablePred R], (∀ j, P j ∨ R j ∨ (¬ P j ∧ ¬ R j)) →
      M + 1 ≤ ∑ j, (if P j then 1 else 0) + ∑ j, (if R j then 1 else 0) +
        ∑ j, (if ¬ P j ∧ ¬ R j then 1 else 0) := by
    intro R _ _
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc M + 1 = ∑ _j : Fin (M + 1), 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases h1 : P j <;> by_cases h2 : R j <;> simp [h1, h2]
  have h1 := e1 Q (fun j => by tauto)
  have h2 := e1 (fun j => Q (j + 1)) (fun j => by tauto)
  have h3 := sum_shift fun j => if Q j then 1 else 0
  beta_reduce at h2 h3
  rw [h3] at h2
  by_cases hs : s
  · simp only [hr, hs, ite_true] at h
    omega
  by_cases hP : ∀ j, ¬ P j
  · simp only [hs, hP, not_false_eq_true, implies_true, and_self, ite_true]
    omega
  simp only [hr, hs, ite_true, ite_false, not_false_eq_true, true_and] at h ⊢
  by_contra hcon
  push Not at hP
  obtain ⟨j0, hj0⟩ := hP
  have z1 : ∑ j, (if ¬ P j ∧ ¬ Q j then 1 else 0) = 0 := by omega
  have z2 : ∑ j, (if ¬ P j ∧ ¬ Q (j + 1) then 1 else 0) = 0 := by omega
  have z3 : Q 0 := by
    by_contra h0
    simp only [h0, not_false_eq_true, ite_true] at hcon
    omega
  rw [sum_eq_zero_iff] at z1 z2
  have y1 : ∀ j, P j ∨ Q j := fun j => by
    have := z1 j (mem_univ j)
    by_contra hc
    rw [not_or] at hc
    simp [hc.1, hc.2] at this
  have y2 : ∀ j, P j ∨ Q (j + 1) := fun j => by
    have := z2 j (mem_univ j)
    by_contra hc
    rw [not_or] at hc
    simp [hc.1, hc.2] at this
  -- both sums are exact, so `P` and `Q` exclude each other
  have excl : ∀ j, ¬ (P j ∧ Q j) := by
    intro j hj
    have : ∑ _j : Fin (M + 1), 1 < ∑ j, ((if P j then 1 else 0) + (if Q j then 1 else 0)) := by
      apply sum_lt_sum
      · intro i _
        rcases y1 i with h1 | h1 <;> simp [h1]
      · exact ⟨j, mem_univ j, by simp [hj.1, hj.2]⟩
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hall := cycle_const (Q := Q) (fun j hj =>
    (y2 j).resolve_left fun hp => excl j ⟨hp, hj⟩) z3
  exact excl j0 ⟨hj0, hall j0⟩

end Family

/-! ## The profiles on arbitrary voters and candidates -/

section Profile

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {p M : ℕ} (c : Cd M ↪ C) (ε : Vt p M ↪ V)

/-- The profile of the family; voters outside the image of `ε` have empty ballots. -/
noncomputable def prof (b1 b2 b3 : Finset (Cd M)) : V → Finset C :=
  Function.extend ε (fun t => (bal b1 b2 b3 t).map c) (fun _ => ∅)

variable {c ε} {b1 b2 b3 : Finset (Cd M)}

theorem prof_apply (t : Vt p M) : prof c ε b1 b2 b3 (ε t) = (bal b1 b2 b3 t).map c :=
  ε.injective.extend_apply _ _ t

theorem prof_of_not (v : V) (h : ¬ ∃ t, ε t = v) : prof c ε b1 b2 b3 v = ∅ :=
  Function.extend_apply' _ _ v h

theorem card_prof (R : Finset C → Prop) [DecidablePred R] (h0 : ¬ R ∅) :
    #{v | R (prof c ε b1 b2 b3 v)} = #{t : Vt p M | R ((bal b1 b2 b3 t).map c)} := by
  rw [← card_map ε]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · intro h
    by_cases hv : ∃ t, ε t = v
    · obtain ⟨t, rfl⟩ := hv
      rw [prof_apply] at h
      exact ⟨t, h, rfl⟩
    · rw [prof_of_not v hv] at h
      exact absurd h h0
  · rintro ⟨t, h, rfl⟩
    rwa [prof_apply]

theorem disjoint_map_left (S : Finset (Cd M)) (W : Finset C) :
    Disjoint (S.map c) W ↔ ∀ x ∈ S, c x ∉ W := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx; exact h (mem_map_of_mem c hx)
  · rintro h d hd
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hd
    exact h x hx

/-- Adding to a parameter ballot. -/
theorem addTo_prof_0 (X : Finset (Cd M)) :
    addTo (prof c ε b1 b2 b3) (ε (sp 0)) (X.map c) = prof c ε (b1 ∪ X) b2 b3 := by
  funext v
  by_cases hv : ∃ t, ε t = v
  · obtain ⟨t, rfl⟩ := hv
    by_cases ht : t = sp 0
    · subst ht
      rw [addTo_apply_self, prof_apply, prof_apply, ← map_union]
      rfl
    · rw [addTo_apply_ne (fun h => ht (ε.injective h)), prof_apply, prof_apply]
      rcases t with t | t | t | t | t | t <;> try rfl
      fin_cases t <;> first | exact absurd rfl ht | rfl
  · rw [addTo_apply_ne (fun h => hv ⟨_, h.symm⟩), prof_of_not v hv, prof_of_not v hv]

theorem addTo_prof_1 (X : Finset (Cd M)) :
    addTo (prof c ε b1 b2 b3) (ε (sp 1)) (X.map c) = prof c ε b1 (b2 ∪ X) b3 := by
  funext v
  by_cases hv : ∃ t, ε t = v
  · obtain ⟨t, rfl⟩ := hv
    by_cases ht : t = sp 1
    · subst ht
      rw [addTo_apply_self, prof_apply, prof_apply, ← map_union]
      rfl
    · rw [addTo_apply_ne (fun h => ht (ε.injective h)), prof_apply, prof_apply]
      rcases t with t | t | t | t | t | t <;> try rfl
      fin_cases t <;> first | exact absurd rfl ht | rfl
  · rw [addTo_apply_ne (fun h => hv ⟨_, h.symm⟩), prof_of_not v hv, prof_of_not v hv]

theorem addTo_prof_2 (X : Finset (Cd M)) :
    addTo (prof c ε b1 b2 b3) (ε (sp 2)) (X.map c) = prof c ε b1 b2 (b3 ∪ X) := by
  funext v
  by_cases hv : ∃ t, ε t = v
  · obtain ⟨t, rfl⟩ := hv
    by_cases ht : t = sp 2
    · subst ht
      rw [addTo_apply_self, prof_apply, prof_apply, ← map_union]
      rfl
    · rw [addTo_apply_ne (fun h => ht (ε.injective h)), prof_apply, prof_apply]
      rcases t with t | t | t | t | t | t <;> try rfl
      fin_cases t <;> first | exact absurd rfl ht | rfl
  · rw [addTo_apply_ne (fun h => hv ⟨_, h.symm⟩), prof_of_not v hv, prof_of_not v hv]

/-! ### Before the first two additions every JR committee contains `v, y, z` -/

theorem jr_count {W : Finset C} (h : JR (p + 2) (prof c ε b1 b2 b3) W) (x : Cd M) :
    #{t : Vt p M | x ∈ bal b1 b2 b3 t ∧ ∀ x' ∈ bal b1 b2 b3 t, c x' ∉ W} < p + 2 := by
  have h1 := h (c x)
  rw [card_prof (fun S => c x ∈ S ∧ Disjoint S W) (by simp)] at h1
  simpa only [mem_map', disjoint_map_left] using h1

/-- The members of `W` with a name. -/
theorem card_named (W : Finset C) : #{x : Cd M | c x ∈ W} ≤ #W := by
  rw [← card_map c]
  apply card_le_card
  intro d hd
  simp only [mem_map, mem_filter, mem_univ, true_and] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  exact hx

theorem jr_start {W : Finset C} (hW : #W ≤ M + 4)
    (h : JR (p + 2) (prof c ε {cy} {cz} (setX M)) W) : (setY M).map c ⊆ W := by
  have hy : c cy ∈ W := by
    by_contra hcon
    have h1 := jr_count h cy
    rw [card_vt] at h1
    simp [bal, hcon, -sum_boole] at h1
  have hz : c cz ∈ W := by
    by_contra hcon
    have h1 := jr_count h cz
    rw [card_vt] at h1
    simp [bal, hcon, -sum_boole] at h1
  have hv : c cv ∈ W := by
    by_contra hcon
    have h1 := jr_count h cv
    rw [card_vt] at h1
    have h2 := (card_named (c := c) W).trans hW
    have h3 := two_free (c cr ∈ W) (c cs ∈ W) (fun j => c (ch j) ∈ W) (fun j => c (ce j) ∈ W)
    simp only [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_five, hy, hz, hcon,
      ite_true, ite_false] at h2
    simp only [cr, cs, ch, ce] at h3
    have h4 := h3 (by omega)
    simp [bal, hcon, setX, -sum_boole] at h1
    simp [-sum_boole] at h4
    simp only [cr, cs, ch, ce] at h1
    omega
  intro d hd
  simp only [setY, map_insert, map_singleton, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> assumption

end Profile

/-! ## The final profile: what the locks can contain -/

section LocksAtE

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {p M : ℕ} {c : Cd M ↪ C} {ε : Vt p M ↪ V}

/-- The final profile: the voters 0 and 1 have the ballot `{v, y, z}`, voter 2 the empty ballot. -/
noncomputable abbrev profE (c : Cd M ↪ C) (ε : Vt p M ↪ V) : V → Finset C :=
  prof c ε (setY M) (setY M) ∅

/-- The voters that can pay for `d0` while avoiding `t0`, counted on the names. -/
def payers (p : ℕ) (d0 t0 : Finset (Cd M)) : ℕ :=
  #{t : Vt p M | ¬ Disjoint (bal (setY M) (setY M) ∅ t) d0 ∧
    Disjoint (bal (setY M) (setY M) ∅ t) t0}

theorem need {q : ℕ} {T D : Finset C} (h : Funded (profE c ε) q {v | Disjoint (profE c ε v) T} D)
    {d0 t0 : Finset (Cd M)} (hd : d0.map c ⊆ D) (ht : t0.map c ⊆ T) :
    q * #d0 ≤ payers p d0 t0 := by
  have h1 := (h.mono subset_rfl hd).card_le
    ({v | ¬ Disjoint (profE c ε v) (d0.map c) ∧ Disjoint (profE c ε v) (t0.map c)} : Finset V) (by
      intro v hv d hd hdv
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => Finset.disjoint_left.1 h hdv hd, Disjoint.mono_right ht hv⟩)
  rw [card_map] at h1
  refine h1.trans_eq ?_
  unfold profE payers
  rw [card_prof (fun S => ¬ Disjoint S (d0.map c) ∧ Disjoint S (t0.map c)) (by simp)]
  simp only [disjoint_map]

theorem named_of_funded {q : ℕ} (hq : 1 ≤ q) {U : Set V} {D : Finset C}
    (h : Funded (profE c ε) q U D) {d : C} (hd : d ∈ D) : ∃ x, c x = d := by
  by_contra hcon
  have h1 := (h.mono subset_rfl (singleton_subset_iff.2 hd)).card_le ∅ (by
    intro v _ d' hd' hdv
    rw [mem_singleton] at hd'
    subst hd'
    exfalso
    unfold profE at hdv
    by_cases hv : ∃ t, ε t = v
    · obtain ⟨t, rfl⟩ := hv
      rw [prof_apply] at hdv
      obtain ⟨x, _, hx⟩ := mem_map.1 hdv
      exact hcon ⟨x, hx⟩
    · rw [prof_of_not v hv] at hdv
      simp at hdv)
  simp at h1
  omega

theorem sum_eq_succ (j : Fin (M + 1)) :
    ∑ i : Fin (M + 1), (if j = i + 1 then 1 else 0) = 1 := by
  rw [sum_shift fun i => if j = i then 1 else 0]
  simp

theorem payers_r : payers p ({cr} : Finset (Cd M)) ∅ ≤ 2 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_s : payers p ({cs} : Finset (Cd M)) ∅ ≤ 2 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_h (j : Fin (M + 1)) : payers p ({ch j} : Finset (Cd M)) ∅ ≤ 2 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_e (j : Fin (M + 1)) (hj : j ≠ 0) : payers p ({ce j} : Finset (Cd M)) ∅ ≤ 2 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole, sum_eq_succ, hj]
theorem payers_e0_s : payers p ({ce 0} : Finset (Cd M)) {cs} ≤ 2 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole, sum_eq_succ]
theorem payers_y_v : payers p ({cy} : Finset (Cd M)) {cv} ≤ p + 1 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_z_v : payers p ({cz} : Finset (Cd M)) {cv} ≤ p + 1 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_e0_v : payers p ({ce 0} : Finset (Cd M)) {cv} ≤ 0 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_z_y : payers p ({cz} : Finset (Cd M)) {cy} ≤ p + 1 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_y_z : payers p ({cy} : Finset (Cd M)) {cz} ≤ p + 1 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]
theorem payers_Y : payers p (setY M) ({cr} ∪ univ.image ce) ≤ 3 * p + 5 := by
  unfold payers; rw [card_vt]; simp [bal, -sum_boole]; omega

theorem funded_names (hp : 1 ≤ p) {T D : Finset C}
    (h : Funded (profE c ε) (p + 2) {v | Disjoint (profE c ε v) T} D) :
    D ⊆ ({cv, cy, cz, ce 0} : Finset (Cd M)).map c := by
  intro d hd
  obtain ⟨x, rfl⟩ := named_of_funded (by omega) h hd
  have h1 := need h (d0 := {x}) (t0 := ∅) (by simpa using hd) (by simp)
  rw [card_singleton] at h1
  rw [mem_map']
  rcases x with x | j | j
  · fin_cases x
    · simp
    · simp
    · simp
    · exfalso; have := h1.trans payers_r; omega
    · exfalso; have := h1.trans payers_s; omega
  · exfalso; have := h1.trans (payers_h j); omega
  · by_cases hj : j = 0
    · subst hj; simp
    · exfalso; have := h1.trans (payers_e j hj); omega

theorem lock_extend [Fintype C] {k q : ℕ} {A : V → Finset C} (hm : k + 1 ≤ Fintype.card C)
    {L T0 : Finset C} (hL : JLock k q A L) (h0 : Disjoint T0 L) (hc : #T0 + #L ≤ k + 1) :
    ∃ T D, T0 ⊆ T ∧ Disjoint T D ∧ #L ≤ #D ∧ Funded A q {v | Disjoint (A v) T} D := by
  obtain ⟨T, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := T0) (t := univ \ L)
    (n := k + 1 - #L) (fun x hx => mem_sdiff.2 ⟨mem_univ x, Finset.disjoint_left.1 h0 hx⟩)
    (by omega) (by rw [card_sdiff_of_subset (subset_univ L), card_univ]; omega)
  have hk := hL.1
  obtain ⟨D, d1, d2, d3⟩ := hL.2 T (disjoint_of_subset_left h2 sdiff_disjoint) (by omega)
  exact ⟨T, D, h1, d1, by omega, d3⟩

/-- The committee `X ∪ {r}`, by names. -/
abbrev setW (M : ℕ) : Finset (Cd M) := insert cr (setX M)

theorem card_setW : #(setW M) = M + 4 := by
  rw [card_insert_of_notMem (by simp), card_setX]

/-- At the final profile every lock is inside `X ∪ {r}`. -/
theorem lock_subset_setW [Fintype C] (hp : 1 ≤ p) (hm : M + 5 ≤ Fintype.card C) {L : Finset C}
    (hL : JLock (M + 4) (p + 2) (profE c ε) L) : L ⊆ (setW M).map c := by
  intro d hd
  by_contra hdW
  have hk := hL.1
  have hsW : c cs ∈ (setW M).map c := mem_map_of_mem c (by simp)
  have hvW : c cv ∈ (setW M).map c := mem_map_of_mem c (by simp)
  by_cases hv : c cv ∈ L
  swap
  · -- a set `T` with `v`: nothing can be funded
    obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := {c cv})
      (disjoint_singleton_left.2 hv) (by rw [card_singleton]; omega)
    have hD := funded_names hp h4
    have hvT : c cv ∈ T := h1 (mem_singleton_self _)
    obtain ⟨d', hd'⟩ : D.Nonempty := card_pos.1 (lt_of_lt_of_le (card_pos.2 ⟨d, hd⟩) h3)
    have ht0 : ({cv} : Finset (Cd M)).map c ⊆ T := by simpa using hvT
    have h5 := hD hd'
    simp only [map_insert, map_singleton, mem_insert, mem_singleton] at h5
    rcases h5 with rfl | rfl | rfl | rfl
    · exact Finset.disjoint_left.1 h2 hvT hd'
    · have := need h4 (d0 := {cy}) (by simpa using hd') ht0
      have := payers_y_v (p := p) (M := M)
      simp at *; omega
    · have := need h4 (d0 := {cz}) (by simpa using hd') ht0
      have := payers_z_v (p := p) (M := M)
      simp at *; omega
    · have := need h4 (d0 := {ce 0}) (by simpa using hd') ht0
      have := payers_e0_v (p := p) (M := M)
      simp at *; omega
  have hdv : d ≠ c cv := fun h => hdW (h ▸ hvW)
  have h2L : 2 ≤ #L := one_lt_card.2 ⟨d, hd, c cv, hv, hdv⟩
  -- a set `T` with `y` or `z`: only `v` and `e 0` can be funded
  have key : ∀ y' z' : Cd M, (∀ D : Finset C, D ⊆ ({cv, cy, cz, ce 0} : Finset (Cd M)).map c →
      c y' ∉ D → c z' ∉ D → D ⊆ {c cv, c (ce 0)}) → y' ≠ cs →
      payers p {z'} {y'} ≤ p + 1 → c y' ∈ L := by
    intro y' z' hsub hys hpay
    by_contra hy
    have hz' : ∀ T D : Finset C, c y' ∈ T → Disjoint T D →
        Funded (profE c ε) (p + 2) {v | Disjoint (profE c ε v) T} D → D ⊆ {c cv, c (ce 0)} := by
      intro T D hT hTD hF
      refine hsub D (funded_names hp hF) (Finset.disjoint_left.1 hTD hT) fun hz => ?_
      have := need hF (d0 := {z'}) (t0 := {y'}) (by simpa using hz) (by simpa using hT)
      rw [card_singleton] at this
      omega
    by_cases h3L : 3 ≤ #L
    · obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := {c y'})
        (disjoint_singleton_left.2 hy) (by rw [card_singleton]; omega)
      have h5 := card_le_card (hz' T D (h1 (mem_singleton_self _)) h2 h4)
      have h6 := card_le_two (a := c cv) (b := c (ce 0))
      omega
    · have hL2 : L = {c cv, d} := by
        symm
        apply eq_of_subset_of_card_le
        · exact insert_subset hv (singleton_subset_iff.2 hd)
        · rw [card_pair hdv.symm]; omega
      have hs : c cs ∉ L := by
        rw [hL2]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => by simpa using c.injective h, fun h => hdW (h ▸ hsW)⟩
      obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := {c y', c cs})
        (by simp [hy, hs]) (by have := card_le_two (a := c y') (b := c cs); omega)
      have h5 := hz' T D (h1 (by simp)) h2 h4
      have h6 : c (ce 0) ∉ D := fun h => by
        have := need h4 (d0 := {ce 0}) (t0 := {cs}) (by simpa using h)
          (by simpa using h1 (by simp))
        have := payers_e0_s (p := p) (M := M)
        simp at *; omega
      have h7 : D ⊆ {c cv} := fun x hx => by
        have := h5 hx
        simp only [mem_insert, mem_singleton] at this ⊢
        exact this.resolve_right fun h => h6 (h ▸ hx)
      have := card_le_card h7
      rw [card_singleton] at this
      omega
  have hy : c cy ∈ L := key cy cz (by
    intro D hD h1 h2 x hx
    have := hD hx
    simp only [map_insert, map_singleton, mem_insert, mem_singleton] at this ⊢
    rcases this with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hx) h1
    · exact absurd (h ▸ hx) h2
    · exact Or.inr h) (by simp) payers_z_y
  have hz : c cz ∈ L := key cz cy (by
    intro D hD h1 h2 x hx
    have := hD hx
    simp only [map_insert, map_singleton, mem_insert, mem_singleton] at this ⊢
    rcases this with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hx) h2
    · exact absurd (h ▸ hx) h1
    · exact Or.inr h) (by simp) payers_y_z
  have hYL : (setY M).map c ⊆ L := by
    intro x hx
    simp only [setY, map_insert, map_singleton, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hYc : #((setY M).map c) = 3 := by rw [card_map]; rfl
  -- without `e 0` only `v, y, z` can be funded
  have hno0 : ∀ D : Finset C, D ⊆ ({cv, cy, cz, ce 0} : Finset (Cd M)).map c → c (ce 0) ∉ D →
      D ⊆ (setY M).map c := by
    intro D hD h1 x hx
    have := hD hx
    simp only [setY, map_insert, map_singleton, mem_insert, mem_singleton] at this ⊢
    rcases this with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hx) h1
  have hL3 : 3 ≤ #L := hYc ▸ card_le_card hYL
  by_cases h3L : #L ≤ 3
  · have hLY : L = (setY M).map c := (eq_of_subset_of_card_le hYL (by omega)).symm
    have hT0 : #(({cr} ∪ univ.image ce : Finset (Cd M)).map c) = M + 2 := by
      rw [card_map, card_union_of_disjoint (by simp), card_image_of_injective]
      · simp; omega
      · intro a b h; simpa using h
    obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL
      (T0 := ({cr} ∪ univ.image ce : Finset (Cd M)).map c)
      (by rw [hLY, disjoint_map]; simp [Finset.disjoint_left]) (by rw [hT0]; omega)
    have h5 : c (ce 0) ∉ D := Finset.disjoint_left.1 h2 (h1 (mem_map_of_mem c (by simp)))
    have h6 := hno0 D (funded_names hp h4) h5
    have h7 : D = (setY M).map c := eq_of_subset_of_card_le h6 (by omega)
    have h8 := need h4 (d0 := setY M) (by rw [h7]) h1
    have h9 := payers_Y (p := p) (M := M)
    have h10 : #(setY M) = 3 := rfl
    rw [h10] at h8
    omega
  by_cases he : c (ce 0) ∈ L
  · by_cases hs : c cs ∈ L
    · obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := ∅) (by simp) (by simp; omega)
      have h5 := card_le_card (funded_names hp h4)
      have h6 : ({cv, cy, cz, ce 0, cs} : Finset (Cd M)).map c ⊆ L := by
        intro x hx
        simp only [map_insert, map_singleton, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h7 := card_le_card h6
      rw [card_map] at h5 h7
      simp at h5 h7
      omega
    · obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := {c cs})
        (disjoint_singleton_left.2 hs) (by rw [card_singleton]; omega)
      have h5 : c (ce 0) ∉ D := fun h => by
        have := need h4 (d0 := {ce 0}) (t0 := {cs}) (by simpa using h) (by simpa using h1)
        have := payers_e0_s (p := p) (M := M)
        simp at *; omega
      have h6 := card_le_card (hno0 D (funded_names hp h4) h5)
      omega
  · obtain ⟨T, D, h1, h2, h3, h4⟩ := lock_extend hm hL (T0 := {c (ce 0)})
      (disjoint_singleton_left.2 he) (by rw [card_singleton]; omega)
    have h5 : c (ce 0) ∉ D := Finset.disjoint_left.1 h2 (h1 (mem_singleton_self _))
    have h6 := card_le_card (hno0 D (funded_names hp h4) h5)
    omega

/-- The committee `X ∪ {r}` has JR at the final profile. -/
theorem jr_setW : JR (p + 2) (profE c ε) ((setW M).map c) := by
  intro d
  by_cases hd : ∃ x, c x = d
  · obtain ⟨x, rfl⟩ := hd
    unfold profE
    rw [card_prof (fun S => c x ∈ S ∧ Disjoint S ((setW M).map c)) (by simp)]
    simp only [mem_map', disjoint_map]
    rw [card_vt]
    simp [bal, -sum_boole]
    rcases x with x | j | j
    · fin_cases x <;> simp
    · simp
    · simp
  · have : #{v | d ∈ profE c ε v ∧ Disjoint (profE c ε v) ((setW M).map c)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro v _ ⟨h1, _⟩
      unfold profE at h1
      by_cases hv : ∃ t, ε t = v
      · obtain ⟨t, rfl⟩ := hv
        rw [prof_apply] at h1
        obtain ⟨x, _, hx⟩ := mem_map.1 h1
        exact hd ⟨x, hx⟩
      · rw [prof_of_not v hv] at h1
        simp at h1
    omega

end LocksAtE

/-! ## The theorem -/

section Main

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]

/-- Let `k ≥ 4`, `q ≥ 3`, `m ≥ 2k - 1` and `n ≥ 3q + 2k - 3`. There are a profile `A`, a set `X` of
`k - 1` candidates and a winner `W` of the rule J at `A` that contains `X` (so `W` has JR), such
that no rule with JR for groups of `q` voters and both clauses has a winner at `A` that contains
`X`. -/
theorem no_rule_elects_X {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q) (hm : 2 * k ≤ Fintype.card C + 1)
    (hn : 3 * q + 2 * k ≤ Fintype.card V + 3) :
    ∃ (A : V → Finset C) (X W : Finset C), #X + 1 = k ∧ X ⊆ W ∧ W ∈ ruleJ k q A ∧
      ∀ f : Rule V C, IsRule k f → HasJR q f → ClauseAll f → ClauseSome f →
        ∀ W' ∈ f A, ¬ X ⊆ W' := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 4 := ⟨k - 4, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  obtain ⟨c⟩ : Nonempty (Cd M ↪ C) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨ε⟩ : Nonempty (Vt p M ↪ V) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨profE c ε, (setX M).map c, (setW M).map c, ?_, ?_, ⟨?_, jr_setW, ?_⟩, ?_⟩
  · rw [card_map, card_setX]
  · exact map_subset_map.2 (subset_insert _ _)
  · rw [card_map, card_setW]
  · classical
    unfold largestLock
    apply Finset.sup_le
    intro L hL
    have hL' : JLock (M + 4) (p + 2) (profE c ε) L := by simpa using hL
    exact lock_subset_setW (by omega) (by omega) hL'
  · intro f hf hJR hall hsome W' hW' hX
    -- voter 2 adds `X`
    obtain ⟨W2, hW2, hX2⟩ := hsome _ (ε (sp 2)) _ ⟨W', hW', hX⟩
    unfold profE at hW2
    rw [addTo_prof_2, empty_union] at hW2
    -- the profile before the voters 0 and 1 add `{v, y, z}`
    have h0 : ∀ W ∈ f (prof c ε {cy} {cz} (setX M)), (setY M).map c ⊆ W := fun W hW =>
      jr_start ((hf _).2 W hW).le (hJR _ W hW)
    have h1 := hall _ (ε (sp 0)) _ h0
    rw [addTo_prof_0] at h1
    have h2 := hall _ (ε (sp 1)) _ h1
    rw [addTo_prof_1] at h2
    have e0 : ({cy} : Finset (Cd M)) ∪ setY M = setY M := by simp
    have e1 : ({cz} : Finset (Cd M)) ∪ setY M = setY M := by simp
    rw [e0, e1] at h2
    have h3 := h2 W2 hW2
    -- `X` and `{v, y, z}` have `k + 1` members together
    have h4 : ({cy, cz} ∪ setX M : Finset (Cd M)).map c ⊆ W2 := by
      rw [map_union]
      refine union_subset ((map_subset_map.2 ?_).trans h3) hX2
      simp
    have h5 := card_le_card h4
    rw [card_map, card_union_of_disjoint (by simp), card_setX, (hf _).2 W2 hW2] at h5
    simp at h5
    omega

/-- For these sizes the rule J does not satisfy the clause "some". -/
theorem ruleJ_not_clauseSome {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (hm : 2 * k ≤ Fintype.card C + 1) (hn : 3 * q + 2 * k ≤ Fintype.card V + 3)
    (hn' : Fintype.card V < q * (k + 1)) : ¬ ClauseSome (ruleJ k q : Rule V C) := by
  intro h
  obtain ⟨A, X, W, _, h2, h3, h4⟩ := no_rule_elects_X (V := V) (C := C) hk hq hm hn
  exact h4 _ (ruleJ_nonempty hn' (by omega)) ruleJ_JR (ruleJ_clauseAll hn') h W h3 h2

/-- Both statements for the group size `q = ⌈n/k⌉`. -/
theorem no_rule_elects_X_ceil {k : ℕ} (hk : 4 ≤ k) (hm : 2 * k ≤ Fintype.card C + 1)
    (hn : 3 * ⌈(Fintype.card V : ℚ) / k⌉₊ + 2 * k ≤ Fintype.card V + 3) :
    (∃ (A : V → Finset C) (X W : Finset C), #X + 1 = k ∧ X ⊆ W ∧
      W ∈ ruleJ k ⌈(Fintype.card V : ℚ) / k⌉₊ A ∧
      ∀ f : Rule V C, IsRule k f → HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f → ClauseAll f →
        ClauseSome f → ∀ W' ∈ f A, ¬ X ⊆ W') ∧
    ¬ ClauseSome (ruleJ k ⌈(Fintype.card V : ℚ) / k⌉₊ : Rule V C) := by
  obtain ⟨h1, h2⟩ := ceil_facts (n := Fintype.card V) (k := k) (by omega) (by omega)
  generalize ⌈(Fintype.card V : ℚ) / k⌉₊ = q at *
  have hq : 3 ≤ q := by
    by_contra hcon
    have : q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl <;> omega
  exact ⟨no_rule_elects_X hk hq hm hn,
    ruleJ_not_clauseSome hk hq hm hn (by rw [mul_add]; omega)⟩

end Main

/-! ## The rule v at the final profile

The definitions of `Good` and `ruleV` are the text of `RuleV.lean`. -/

section RuleVDefinition

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- `P` is `W`-good: it is not empty, and its members get disjoint groups of `q` voters who approve
"their" member and approve inside `W` only members of `P`. -/
def Good (q : ℕ) (A : V → Finset C) (W P : Finset C) : Prop :=
  P.Nonempty ∧ Funded A q {v | A v ∩ W ⊆ P} P

/-- The rule v: the committees `W` with `k` members such that every `W`-good set is inside `W`. -/
def ruleV (k q : ℕ) : Rule V C :=
  fun A => {W | #W = k ∧ ∀ P, Good q A W P → P ⊆ W}

end RuleVDefinition

section GoodAtE

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {p M : ℕ} {c : Cd M ↪ C} {ε : Vt p M ↪ V}

/-- The members of `X ∪ {r}` other than `v`: `r`, `s` and all `h j`. -/
abbrev setT (M : ℕ) : Finset (Cd M) := {cr, cs} ∪ univ.image ch

/-- Funding by the voters whose ballots meet `W` only inside `P`: a voter who pays for a member of
`d0` approves no member of `W` outside `P`. The count is on the names, as in `need`. -/
theorem needGood {q : ℕ} {W P : Finset C}
    (h : Funded (profE c ε) q {v | profE c ε v ∩ W ⊆ P} P)
    {d0 t0 : Finset (Cd M)} (hd : d0.map c ⊆ P) (ht : t0.map c ⊆ W)
    (htP : Disjoint (t0.map c) P) : q * #d0 ≤ payers p d0 t0 := by
  have h1 := (h.mono subset_rfl hd).card_le
    ({v | ¬ Disjoint (profE c ε v) (d0.map c) ∧ Disjoint (profE c ε v) (t0.map c)} : Finset V) (by
      intro v hv d hd hdv
      have hv' : profE c ε v ∩ W ⊆ P := hv
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => Finset.disjoint_left.1 h hdv hd, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxt
      exact Finset.disjoint_left.1 htP hxt (hv' (mem_inter.2 ⟨hx, ht hxt⟩)))
  rw [card_map] at h1
  refine h1.trans_eq ?_
  unfold profE payers
  rw [card_prof (fun S => ¬ Disjoint S (d0.map c) ∧ Disjoint S (t0.map c)) (by simp)]
  simp only [disjoint_map]

theorem payers_e0_T : payers p ({ce 0} : Finset (Cd M)) (setT M) ≤ 0 := by
  unfold payers; rw [card_vt]; simp [bal, setT, -sum_boole]
theorem payers_vy_T : payers p ({cv, cy} : Finset (Cd M)) (setT M) ≤ 2 * p + 3 := by
  unfold payers; rw [card_vt]; simp [bal, setT, -sum_boole]; omega
theorem payers_vz_T : payers p ({cv, cz} : Finset (Cd M)) (setT M) ≤ 2 * p + 3 := by
  unfold payers; rw [card_vt]; simp [bal, setT, -sum_boole]; omega

/-- At the final profile the committee `X ∪ {r}` is a winner of the rule v: every good set for it
is inside it. -/
theorem setW_mem_ruleV (hp : 1 ≤ p) :
    (setW M).map c ∈ ruleV (M + 4) (p + 2) (profE c ε) := by
  refine ⟨by rw [card_map, card_setW], ?_⟩
  rintro P ⟨_, hF⟩
  -- a funded set has only the names `v`, `y`, `z`, `e 0`
  have hnames : P ⊆ ({cv, cy, cz, ce 0} : Finset (Cd M)).map c :=
    funded_names (T := ∅) hp (hF.mono (fun v _ => Finset.disjoint_empty_right _) subset_rfl)
  have hTW : (setT M).map c ⊆ (setW M).map c := by
    refine map_subset_map.2 fun x hx => ?_
    simp only [setT, setW, setX, mem_union, mem_insert, mem_singleton, mem_image, mem_univ,
      true_and] at hx ⊢
    tauto
  have hTP : Disjoint ((setT M).map c) P := by
    rw [disjoint_map_left]
    intro x hx hxP
    have h1 := hnames hxP
    rw [mem_map'] at h1
    simp only [setT, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hx h1
    rcases hx with (rfl | rfl) | ⟨j, rfl⟩ <;> simp at h1
  have hvW : c cv ∈ (setW M).map c := mem_map_of_mem c (by simp)
  -- `e 0` is not in `P`: all its supporters approve `s` or some `h j`
  have he : c (ce 0) ∉ P := by
    intro he
    have h1 := needGood hF (d0 := {ce 0}) (t0 := setT M)
      (by rw [map_singleton]; exact singleton_subset_iff.2 he) hTW hTP
    have h2 := payers_e0_T (p := p) (M := M)
    rw [card_singleton] at h1
    omega
  -- `y` (and in the same way `z`) is not in `P`
  have hy : ∀ y' : Cd M, c y' ∈ P → payers p {y'} {cv} ≤ p + 1 →
      payers p {cv, y'} (setT M) ≤ 2 * p + 3 → cv ≠ y' → False := by
    intro y' hy' h1 h2 hne
    by_cases hv : c cv ∈ P
    · have h3 := needGood hF (d0 := {cv, y'}) (t0 := setT M) (by
        intro d hd
        simp only [map_insert, map_singleton, mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact hv
        · exact hy') hTW hTP
      rw [card_pair hne] at h3
      omega
    · have h3 := needGood hF (d0 := {y'}) (t0 := {cv})
        (by rw [map_singleton]; exact singleton_subset_iff.2 hy')
        (by rw [map_singleton]; exact singleton_subset_iff.2 hvW)
        (by rw [map_singleton]; exact disjoint_singleton_left.2 hv)
      rw [card_singleton] at h3
      omega
  intro d hdP
  by_contra hdW
  have hd := hnames hdP
  simp only [map_insert, map_singleton, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hdW hvW
  · exact hy cy hdP payers_y_v payers_vy_T (by simp)
  · exact hy cz hdP payers_z_v payers_vz_T (by simp)
  · exact he hdP

end GoodAtE

/-! ## Theorem D(c) with both rules -/

section MainV

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]

/-- Theorem D(c) with the statement on the rule v. Let `k ≥ 4`, `q ≥ 3`, `m ≥ 2k - 1` and
`n ≥ 3q + 2k - 3`. There are a profile `A`, a set `X` of `k - 1` candidates and a committee `W`
that contains `X` and is a winner of the rule J and of the rule v at `A`, such that no rule with
JR for groups of `q` voters and both clauses has a winner at `A` that contains `X`. The profile,
`X` and `W` are those of `no_rule_elects_X`, and the proof of the last part is the same text. -/
theorem no_rule_elects_X_both {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (hm : 2 * k ≤ Fintype.card C + 1) (hnq : 3 * q + 2 * k ≤ Fintype.card V + 3) :
    ∃ (A : V → Finset C) (X W : Finset C), #X + 1 = k ∧ X ⊆ W ∧ W ∈ ruleJ k q A ∧
      W ∈ ruleV k q A ∧
      ∀ f : Rule V C, IsRule k f → HasJR q f → ClauseAll f → ClauseSome f →
        ∀ W' ∈ f A, ¬ X ⊆ W' := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 4 := ⟨k - 4, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  obtain ⟨c⟩ : Nonempty (Cd M ↪ C) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨ε⟩ : Nonempty (Vt p M ↪ V) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨profE c ε, (setX M).map c, (setW M).map c, ?_, ?_, ⟨?_, jr_setW, ?_⟩,
    setW_mem_ruleV (by omega), ?_⟩
  · rw [card_map, card_setX]
  · exact map_subset_map.2 (subset_insert _ _)
  · rw [card_map, card_setW]
  · classical
    unfold largestLock
    apply Finset.sup_le
    intro L hL
    have hL' : JLock (M + 4) (p + 2) (profE c ε) L := by simpa using hL
    exact lock_subset_setW (by omega) (by omega) hL'
  · intro f hf hJR hall hsome W' hW' hX
    -- voter 2 adds `X`
    obtain ⟨W2, hW2, hX2⟩ := hsome _ (ε (sp 2)) _ ⟨W', hW', hX⟩
    unfold profE at hW2
    rw [addTo_prof_2, empty_union] at hW2
    -- the profile before the voters 0 and 1 add `{v, y, z}`
    have h0 : ∀ W ∈ f (prof c ε {cy} {cz} (setX M)), (setY M).map c ⊆ W := fun W hW =>
      jr_start ((hf _).2 W hW).le (hJR _ W hW)
    have h1 := hall _ (ε (sp 0)) _ h0
    rw [addTo_prof_0] at h1
    have h2 := hall _ (ε (sp 1)) _ h1
    rw [addTo_prof_1] at h2
    have e0 : ({cy} : Finset (Cd M)) ∪ setY M = setY M := by simp
    have e1 : ({cz} : Finset (Cd M)) ∪ setY M = setY M := by simp
    rw [e0, e1] at h2
    have h3 := h2 W2 hW2
    -- `X` and `{v, y, z}` have `k + 1` members together
    have h4 : ({cy, cz} ∪ setX M : Finset (Cd M)).map c ⊆ W2 := by
      rw [map_union]
      refine union_subset ((map_subset_map.2 ?_).trans h3) hX2
      simp
    have h5 := card_le_card h4
    rw [card_map, card_union_of_disjoint (by simp), card_setX, (hf _).2 W2 hW2] at h5
    simp at h5
    omega

/-- The same for the group size `q = ⌈n/k⌉`: Theorem D(c) of the paper, with the winner of the lock
rule and of the good-set rule. -/
theorem no_rule_elects_X_both_ceil {k : ℕ} (hk : 4 ≤ k) (hm : 2 * k ≤ Fintype.card C + 1)
    (hn : 3 * ⌈(Fintype.card V : ℚ) / k⌉₊ + 2 * k ≤ Fintype.card V + 3) :
    ∃ (A : V → Finset C) (X W : Finset C), #X + 1 = k ∧ X ⊆ W ∧
      W ∈ ruleJ k ⌈(Fintype.card V : ℚ) / k⌉₊ A ∧ W ∈ ruleV k ⌈(Fintype.card V : ℚ) / k⌉₊ A ∧
      ∀ f : Rule V C, IsRule k f → HasJR ⌈(Fintype.card V : ℚ) / k⌉₊ f → ClauseAll f →
        ClauseSome f → ∀ W' ∈ f A, ¬ X ⊆ W' := by
  obtain ⟨h1, h2⟩ := ceil_facts (n := Fintype.card V) (k := k) (by omega) (by omega)
  generalize ⌈(Fintype.card V : ℚ) / k⌉₊ = q at *
  have hq : 3 ≤ q := by
    by_contra hcon
    have : q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl <;> omega
  exact no_rule_elects_X_both hk hq hm hn

end MainV

#print axioms ruleJ_nonempty
#print axioms ruleJ_JR
#print axioms ruleJ_clauseAll
#print axioms no_rule_elects_X
#print axioms ruleJ_not_clauseSome
#print axioms no_rule_elects_X_ceil
#print axioms setW_mem_ruleV
#print axioms no_rule_elects_X_both
#print axioms no_rule_elects_X_both_ceil

end CU76
