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
