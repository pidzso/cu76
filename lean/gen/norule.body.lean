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
