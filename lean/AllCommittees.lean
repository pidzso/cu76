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

#print axioms jr_before
#print axioms ejr_before
#print axioms ejr_after
#print axioms pjrplus_before
#print axioms pjrplus_after
#print axioms all_JR_fails
#print axioms all_PJR_fails
#print axioms all_EJR_fails
#print axioms all_PJRplus_fails
#print axioms ejrplus_before
#print axioms ejrplus_exists
#print axioms ejrplus_after
#print axioms all_EJRplus_fails
#print axioms all_EJRplus_clauseSome
#print axioms all_EJRplus_clauseAll_singleton
#print axioms all_JR_violates
#print axioms all_PJR_violates
#print axioms all_EJR_violates
#print axioms all_PJRplus_violates
#print axioms all_EJRplus_violates

end CU76
