/-! ## The rule "all committees with EJR+": the last statement of Proposition 8.1

For all sizes the rule satisfies the clause "some" for every set `X`, and the clause "all" for
every set with one member. -/

section EJRplusRule

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]
variable {k : ℕ} {A : V → Finset C} {W : Finset C}

/-- A candidate outside `X` that is approved after the addition of `X` was approved before. -/
theorem mem_of_mem_addTo {i v : V} {X : Finset C} {c : C} (hc : c ∉ X)
    (h : c ∈ addTo A i X v) : c ∈ A v := by
  by_cases hv : v = i
  · subst hv
    rw [addTo_apply_self, mem_union] at h
    exact h.resolve_right hc
  · rwa [addTo_apply_ne hv] at h

/-- If `W` has EJR+ and `X` is inside `W`, then `W` has EJR+ after a voter has added `X`. -/
theorem ejrplus_addTo (h : EJRplus k A W) {X : Finset C} (hX : X ⊆ W) (i : V) :
    EJRplus k (addTo A i X) W := by
  intro c hc l hl G hG hcG
  obtain ⟨v, hv, h1⟩ := h c hc l hl G hG fun v hv =>
    mem_of_mem_addTo (fun hx => hc (hX hx)) (hcG v hv)
  exact ⟨v, hv, h1.trans (card_le_card (inter_subset_inter (subset_addTo i X v) subset_rfl))⟩

/-- If `W` has EJR+ after a voter has added the single candidate `x`, and `x` is not in `W`, then
`W` had EJR+ before. -/
theorem ejrplus_of_addTo_singleton {i : V} {x : C} (hx : x ∉ W)
    (h : EJRplus k (addTo A i {x}) W) : EJRplus k A W := by
  intro c hc l hl G hG hcG
  obtain ⟨v, hv, h1⟩ := h c hc l hl G hG fun v hv => subset_addTo i {x} v (hcG v hv)
  refine ⟨v, hv, h1.trans (card_le_card ?_)⟩
  intro d hd
  rw [mem_inter] at hd ⊢
  refine ⟨mem_of_mem_addTo (i := i) (X := {x}) ?_ hd.1, hd.2⟩
  intro hdx
  rw [mem_singleton] at hdx
  subst hdx
  exact hx hd.2

/-- Proposition 8.1, last statement: the rule "all committees with EJR+" satisfies the clause
"some" for every set `X`, for all voters, candidates and committee sizes. The winner that contains
`X` stays a winner. -/
theorem all_EJRplus_clauseSome (k : ℕ) :
    ClauseSome (allWith k (EJRplus (V := V) (C := C) k)) := by
  rintro A i X ⟨W, hW, hXW⟩
  exact ⟨W, ⟨hW.1, ejrplus_addTo hW.2 hXW i⟩, hXW⟩

/-- Proposition 8.1, last statement: the rule "all committees with EJR+" satisfies the clause
"all" for every set with one member. -/
theorem all_EJRplus_clauseAll_singleton (k : ℕ) (A : V → Finset C) (i : V) (x : C)
    (h : ∀ W ∈ allWith k (EJRplus k) A, {x} ⊆ W) :
    ∀ W ∈ allWith k (EJRplus k) (addTo A i {x}), {x} ⊆ W := by
  intro W hW
  by_contra hx
  rw [singleton_subset_iff] at hx
  exact hx (singleton_subset_iff.1 (h W ⟨hW.1, ejrplus_of_addTo_singleton hx hW.2⟩))

end EJRplusRule

/-! ## Proposition 8.1(a) and (b) with the winners before the change

`¬ ClauseAllDisjoint` alone would also hold for a rule with no winner at the old profile. The
following form names the profile, the voter and the set, and says that the rule has a winner at
the old profile. -/

section Violation

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A violation of the clause "all" for a non-empty set `X` with at most `k` members that is
disjoint from the ballot: the rule has a winner at `A`, all its winners at `A` contain `X`, and
after voter `i` has added `X` some winner does not contain `X`. -/
def ViolatesAllDisjoint (k : ℕ) (f : Rule V C) : Prop :=
  ∃ (A : V → Finset C) (i : V) (X : Finset C), X.Nonempty ∧ #X ≤ k ∧ Disjoint X (A i) ∧
    (f A).Nonempty ∧ (∀ W ∈ f A, X ⊆ W) ∧ ∃ W ∈ f (addTo A i X), ¬ X ⊆ W

end Violation

theorem ViolatesAllDisjoint.not_clause {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    [Fintype C] {k : ℕ} {f : Rule V C} (h : ViolatesAllDisjoint k f) : ¬ ClauseAllDisjoint k f := by
  intro hc
  obtain ⟨A, i, X, h1, h2, h3, _, h5, W, hW, hXW⟩ := h
  exact hXW (hc A i X h1 h2 h3 h5 W hW)

/-- The first pair of profiles: a property that implies JR, holds for `{a, b, c, d}` before the
change and for `{b, d, e, f}` after it. -/
theorem violates_of_jr {P : (Fin 8 → Finset (Fin 6)) → Finset (Fin 6) → Prop}
    (hJR : ∀ A W, P A W → JRusual 4 A W) (hb : P A1 {0, 1, 2, 3}) (hP : P F1 {1, 3, 4, 5}) :
    ViolatesAllDisjoint 4 (allWith 4 P) := by
  refine ⟨A1, 0, {1, 2}, by decide, by decide, by decide, ⟨{0, 1, 2, 3}, by decide, hb⟩, ?_, ?_⟩
  · intro W hW
    have h2 := hJR _ _ hW.2
    unfold JRusual at h2
    rw [ceil_eight] at h2
    exact jr_before W hW.1 h2
  · rw [addTo_A1]
    exact ⟨{1, 3, 4, 5}, ⟨by decide, hP⟩, by decide⟩

/-- Proposition 8.1(a) for JR. -/
theorem all_JR_violates :
    ViolatesAllDisjoint 4 (allWith 4 (JRusual (V := Fin 8) (C := Fin 6) 4)) :=
  violates_of_jr (fun _ _ h => h) (ejr_before.pjr.jr (by norm_num) (by simp))
    (ejr_after.pjr.jr (by norm_num) (by simp))

/-- Proposition 8.1(a) for PJR. -/
theorem all_PJR_violates : ViolatesAllDisjoint 4 (allWith 4 (PJR (V := Fin 8) (C := Fin 6) 4)) :=
  violates_of_jr (fun _ _ h => h.jr (by norm_num) (by simp)) ejr_before.pjr ejr_after.pjr

/-- Proposition 8.1(a) for EJR. -/
theorem all_EJR_violates : ViolatesAllDisjoint 4 (allWith 4 (EJR (V := Fin 8) (C := Fin 6) 4)) :=
  violates_of_jr (fun _ _ h => h.pjr.jr (by norm_num) (by simp)) ejr_before ejr_after

/-- Proposition 8.1(b) for PJR+. -/
theorem all_PJRplus_violates :
    ViolatesAllDisjoint 4 (allWith 4 (PJRplus (V := Fin 8) (C := Fin 6) 4)) :=
  violates_of_jr (fun _ _ h => h.jr (by norm_num) (by simp)) pjrplus_before pjrplus_after

/-- Proposition 8.1(b) for EJR+, with the second pair of profiles. -/
theorem all_EJRplus_violates :
    ViolatesAllDisjoint 4 (allWith 4 (EJRplus (V := Fin 8) (C := Fin 6) 4)) := by
  refine ⟨A2, 6, {0, 2}, by decide, by decide, by decide, ⟨{0, 1, 2, 3}, by decide, ejrplus_exists⟩,
    fun W hW => ejrplus_before W hW.1 hW.2, ?_⟩
  rw [addTo_A2]
  exact ⟨{0, 3, 4, 5}, ⟨by decide, ejrplus_after⟩, by decide⟩
