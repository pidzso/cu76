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
