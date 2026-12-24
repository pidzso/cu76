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

