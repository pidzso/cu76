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
