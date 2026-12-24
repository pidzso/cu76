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
