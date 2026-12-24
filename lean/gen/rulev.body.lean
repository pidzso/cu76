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

