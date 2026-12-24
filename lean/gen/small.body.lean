/-! ## The usual proportionality axioms -/

section Axioms

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype C]

/-- The candidates approved by all voters of `G`. -/
def common (A : V → Finset C) (G : Finset V) : Finset C := {c | ∀ v ∈ G, c ∈ A v}

/-- Proportional justified representation: if `G` has at least `l n / k` voters with at least `l`
common candidates, then at least `l` winners are approved by some member of `G`. -/
def PJR (k : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ l ∈ Icc 1 k, ∀ G : Finset V, l * Fintype.card V ≤ k * #G → l ≤ #(common A G) →
    l ≤ #(G.biUnion A ∩ W)

/-- Extended justified representation: some member of `G` approves at least `l` winners. -/
def EJR (k : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ l ∈ Icc 1 k, ∀ G : Finset V, l * Fintype.card V ≤ k * #G → l ≤ #(common A G) →
    ∃ v ∈ G, l ≤ #(A v ∩ W)

/-- PJR+: at least `l n / k` voters with a common candidate outside `W` have together at least `l`
approved winners. -/
def PJRplus (k : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ c, c ∉ W → ∀ l ∈ Icc 1 k, ∀ G : Finset V, l * Fintype.card V ≤ k * #G → (∀ v ∈ G, c ∈ A v) →
    l ≤ #(G.biUnion A ∩ W)

/-- EJR+: among at least `l n / k` voters with a common candidate outside `W` some voter approves
at least `l` winners. -/
def EJRplus (k : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  ∀ c, c ∉ W → ∀ l ∈ Icc 1 k, ∀ G : Finset V, l * Fintype.card V ≤ k * #G → (∀ v ∈ G, c ∈ A v) →
    ∃ v ∈ G, l ≤ #(A v ∩ W)

/-- Clause "all" for disjoint sets: only non-empty sets `X` with at most `k` members that are
disjoint from the ballot. -/
def ClauseAllDisjoint (k : ℕ) (f : Rule V C) : Prop :=
  ∀ (A : V → Finset C) (i : V) (X : Finset C), X.Nonempty → #X ≤ k → Disjoint X (A i) →
    (∀ W ∈ f A, X ⊆ W) → ∀ W ∈ f (addTo A i X), X ⊆ W

theorem ClauseAll.disjoint {f : Rule V C} (h : ClauseAll f) (k : ℕ) : ClauseAllDisjoint k f :=
  fun A i X _ _ _ => h A i X

/-- The rule "all committees of size `k` with the property `P`". -/
def allWith (k : ℕ) (P : (V → Finset C) → Finset C → Prop) : Rule V C :=
  fun A => {W | #W = k ∧ P A W}

/-- JR for the group size `⌈n/k⌉`. -/
def JRusual (k : ℕ) (A : V → Finset C) (W : Finset C) : Prop :=
  JR ⌈(Fintype.card V : ℚ) / k⌉₊ A W

variable {k : ℕ} {A : V → Finset C} {W : Finset C}

theorem EJR.pjr (h : EJR k A W) : PJR k A W := by
  intro l hl G h1 h2
  obtain ⟨v, hv, h3⟩ := h l hl G h1 h2
  exact h3.trans (card_le_card (inter_subset_inter (subset_biUnion_of_mem A hv) subset_rfl))

theorem jr_of_groups (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V)
    (h : ∀ c, c ∉ W → ∀ G : Finset V, Fintype.card V ≤ k * #G → (∀ v ∈ G, c ∈ A v) →
      1 ≤ #(G.biUnion A ∩ W)) : JRusual k A W := by
  intro c
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := ceil_facts hn hk
  set G : Finset V := {v | c ∈ A v ∧ Disjoint (A v) W} with hG
  have hmem : ∀ v ∈ G, c ∈ A v ∧ Disjoint (A v) W := fun v hv => by simpa [hG] using hv
  obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le h1 hcon)
  have hc : c ∉ W := Finset.disjoint_left.1 (hmem v hv).2 (hmem v hv).1
  have h3 := h c hc G (h2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left k hcon))
    fun v hv => (hmem v hv).1
  obtain ⟨x, hx⟩ := card_pos.1 h3
  rw [mem_inter, mem_biUnion] at hx
  obtain ⟨⟨u, hu, hxu⟩, hxW⟩ := hx
  exact Finset.disjoint_left.1 (hmem u hu).2 hxu hxW

theorem PJR.jr (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V) (h : PJR k A W) : JRusual k A W := by
  refine jr_of_groups hk hn fun c _ G h1 h2 => h 1 (mem_Icc.2 ⟨le_rfl, hk⟩) G (by omega) ?_
  exact card_pos.2 ⟨c, by simpa [common] using h2⟩

theorem PJRplus.jr (hk : 1 ≤ k) (hn : 1 ≤ Fintype.card V) (h : PJRplus k A W) :
    JRusual k A W :=
  jr_of_groups hk hn fun c hc G h1 h2 => h c hc 1 (mem_Icc.2 ⟨le_rfl, hk⟩) G (by omega) h2

end Axioms

/-! ## The first profile: ballots a, a, b, b, cd, ce, cf, c; the first voter adds {b, c}

The candidates a, ..., f are 0, ..., 5. -/

def A1 : Fin 8 → Finset (Fin 6) := ![{0}, {0}, {1}, {1}, {2, 3}, {2, 4}, {2, 5}, {2}]

/-- The profile after the addition. -/
def F1 : Fin 8 → Finset (Fin 6) := ![{0, 1, 2}, {0}, {1}, {1}, {2, 3}, {2, 4}, {2, 5}, {2}]

theorem addTo_A1 : addTo A1 0 {1, 2} = F1 := by
  unfold addTo; decide +kernel

theorem ceil_eight : ⌈(Fintype.card (Fin 8) : ℚ) / (4 : ℕ)⌉₊ = 2 := by
  rw [Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Every JR committee at the first profile contains b and c. -/
theorem jr_before : ∀ W : Finset (Fin 6), #W = 4 → JR 2 A1 W → {1, 2} ⊆ W := by
  unfold JR; decide +kernel

/-- The committee {b, d, e, f} has EJR and PJR+ after the addition; the committee {a, b, c, d}
has EJR and PJR+ before it. -/
theorem ejr_after : EJR 4 F1 {1, 3, 4, 5} := by unfold EJR common; decide +kernel
theorem pjrplus_after : PJRplus 4 F1 {1, 3, 4, 5} := by unfold PJRplus; decide +kernel
theorem ejr_before : EJR 4 A1 {0, 1, 2, 3} := by unfold EJR common; decide +kernel
theorem pjrplus_before : PJRplus 4 A1 {0, 1, 2, 3} := by unfold PJRplus; decide +kernel

/-- Every rule whose winners have JR and that elects `{b, d, e, f}` after the addition violates the
clause "all", for a set disjoint from the ballot. -/
theorem fails_of_jr {P : (Fin 8 → Finset (Fin 6)) → Finset (Fin 6) → Prop}
    (hJR : ∀ A W, P A W → JRusual 4 A W) (hP : P F1 {1, 3, 4, 5}) :
    ¬ ClauseAllDisjoint 4 (allWith 4 P) := by
  intro h
  have h1 := h A1 0 {1, 2} (by decide) (by decide) (by decide) (by
    intro W hW
    have h2 := hJR _ _ hW.2
    unfold JRusual at h2
    rw [ceil_eight] at h2
    exact jr_before W hW.1 h2)
  rw [addTo_A1] at h1
  exact absurd (h1 {1, 3, 4, 5} ⟨by decide, hP⟩) (by decide)

/-- The rule "all committees with JR" violates the clause "all" for disjoint sets. -/
theorem all_JR_fails : ¬ ClauseAllDisjoint 4 (allWith 4 (JRusual (V := Fin 8) (C := Fin 6) 4)) :=
  fails_of_jr (fun _ _ h => h) (ejr_after.pjr.jr (by norm_num) (by simp))

/-- The rule "all committees with PJR" violates the clause "all" for disjoint sets. -/
theorem all_PJR_fails : ¬ ClauseAllDisjoint 4 (allWith 4 (PJR (V := Fin 8) (C := Fin 6) 4)) :=
  fails_of_jr (fun _ _ h => h.jr (by norm_num) (by simp)) ejr_after.pjr

/-- The rule "all committees with EJR" violates the clause "all" for disjoint sets. -/
theorem all_EJR_fails : ¬ ClauseAllDisjoint 4 (allWith 4 (EJR (V := Fin 8) (C := Fin 6) 4)) :=
  fails_of_jr (fun _ _ h => h.pjr.jr (by norm_num) (by simp)) ejr_after

/-- The rule "all committees with PJR+" violates the clause "all" for disjoint sets. -/
theorem all_PJRplus_fails :
    ¬ ClauseAllDisjoint 4 (allWith 4 (PJRplus (V := Fin 8) (C := Fin 6) 4)) :=
  fails_of_jr (fun _ _ h => h.jr (by norm_num) (by simp)) pjrplus_after

/-! ## The second profile: ballots ab, ab, ab, c, ac, cd, bf, cef; the voter bf adds {a, c} -/

def A2 : Fin 8 → Finset (Fin 6) :=
  ![{0, 1}, {0, 1}, {0, 1}, {2}, {0, 2}, {2, 3}, {1, 5}, {2, 4, 5}]

/-- The profile after the addition. -/
def F2 : Fin 8 → Finset (Fin 6) :=
  ![{0, 1}, {0, 1}, {0, 1}, {2}, {0, 2}, {2, 3}, {0, 1, 2, 5}, {2, 4, 5}]

theorem addTo_A2 : addTo A2 6 {0, 2} = F2 := by
  unfold addTo; decide +kernel

/-- Every EJR+ committee at the second profile contains a and c. -/
theorem ejrplus_before : ∀ W : Finset (Fin 6), #W = 4 → EJRplus 4 A2 W → {0, 2} ⊆ W := by
  unfold EJRplus; decide +kernel

theorem ejrplus_exists : EJRplus 4 A2 {0, 1, 2, 3} := by unfold EJRplus; decide +kernel
theorem ejrplus_after : EJRplus 4 F2 {0, 3, 4, 5} := by unfold EJRplus; decide +kernel

/-- The rule "all committees with EJR+" violates the clause "all" for disjoint sets. -/
theorem all_EJRplus_fails :
    ¬ ClauseAllDisjoint 4 (allWith 4 (EJRplus (V := Fin 8) (C := Fin 6) 4)) := by
  intro h
  have h1 := h A2 6 {0, 2} (by decide) (by decide) (by decide)
    (fun W hW => ejrplus_before W hW.1 hW.2)
  rw [addTo_A2] at h1
  exact absurd (h1 {0, 3, 4, 5} ⟨by decide, ejrplus_after⟩) (by decide)
