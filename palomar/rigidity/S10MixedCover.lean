/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S10MaximalClique
public import S10MixedCore
public import S10Twins

@[expose] public section

/-!
# S10: fractional antibalanced covers on an incomplete host

The clique consists of actual host edges. Its columns are filled separately,
preserving every present incidence. No globally completed signed graph is
assumed to satisfy the host's codegree bounds.

Under the original mixed region and the minority mass bound, the minority
has no negative actual triangle and every actual internal edge is twin.
If the minority has more than `2 * D` vertices, the actual graph bounds also
give twin transitivity, and the whole minority is a single twin class.
-/

noncomputable section

namespace DLP.S10MixedCover

open Finset DLP.S10FractionalCover DLP.S10MaximalClique DLP.S10MixedCore DLP.S11Density

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A signed switched clique whose underlying pairs are actual host edges. -/
def HostSwitchClique (f : V → V → Bool) (p : V → Bool)
    (K : Finset V) (g : V → Bool) : Prop :=
  SwitchClique f p K g ∧
    ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G.Adj i j

def MaximumHostSwitchClique (f : V → V → Bool) (p : V → Bool)
    (K : Finset V) (g : V → Bool) : Prop :=
  HostSwitchClique G f p K g ∧
    ∀ L h, HostSwitchClique G f p L h → L.card ≤ K.card

omit [DecidableRel G.Adj] in
/-- Finite maximization is over both the actual clique and its switch. -/
theorem exists_maximum_host_switch_clique
    (f : V → V → Bool) (p : V → Bool) (K₀ : Finset V) (g₀ : V → Bool)
    (hseed : HostSwitchClique G f p K₀ g₀) :
    ∃ K g, K₀.card ≤ K.card ∧ MaximumHostSwitchClique G f p K g := by
  classical
  let candidates : Finset (Finset V × (V → Bool)) :=
    Finset.univ.filter (fun z => HostSwitchClique G f p z.1 z.2)
  have hmem : (K₀, g₀) ∈ candidates := by simp [candidates, hseed]
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image candidates
    (fun z => z.1.card) ⟨(K₀, g₀), hmem⟩
  refine ⟨z.1, z.2, hmax (K₀, g₀) hmem, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hz).2
  · intro L h hclique
    apply hmax (L, h)
    simp [candidates, hclique]

omit [Fintype V] [DecidableRel G.Adj] in
/-- An actual common neighbour with constant column can be appended, after
changing only its switching sign. -/
theorem extend_constant_host_column
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hK : HostSwitchClique G f p K g)
    (x : V) (hx : x ∉ K) (hpx : p x = true) (c : Bool)
    (hadj : ∀ i ∈ K, G.Adj i x)
    (hconstant : ∀ i ∈ K, switched f g i x = c) :
    HostSwitchClique G f p (insert x K) (extendSwitch g x c) := by
  refine ⟨extend_constant_column f p K g hsym hK.1 x hx hpx c hconstant, ?_⟩
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with hix | hi
  · subst i
    have hjK : j ∈ K := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hij)
    exact (hadj j hjK).symm
  · rcases Finset.mem_insert.mp hj with hjx | hj
    · subst j
      exact hadj i hi
    · exact hK.2 i hi j hj hij

omit [Fintype V] [DecidableRel G.Adj] in
/-- A fully present minority column cannot be constant on a maximum clique. -/
theorem maximum_host_no_constant_column
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hmax : MaximumHostSwitchClique G f p K g)
    (x : V) (hpx : p x = true) (hadj : ∀ i ∈ K, G.Adj i x) (c : Bool) :
    ¬ (∀ i ∈ K, switched f g i x = c) := by
  intro hconstant
  have hx : x ∉ K := by
    intro hx
    simpa using hadj x hx
  have hnew := extend_constant_host_column G f p K g hsym hmax.1
    x hx hpx c hadj hconstant
  have hcard := hmax.2 (insert x K) (extendSwitch g x c) hnew
  rw [Finset.card_insert_of_notMem hx] at hcard
  omega

/-- Filling a single absent entry suffices to obtain both signs; an entirely
present column instead uses the supplied genuine nonconstant condition. -/
theorem fill_column_with_both_signs
    {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → Bool) (present : I → Prop)
    (hsize : 2 ≤ Fintype.card I)
    (hfull : (∀ i, present i) → (∃ i, s i = true) ∧ ∃ i, s i = false) :
    ∃ t : I → Bool, (∀ i, present i → t i = s i) ∧
      (∃ i, t i = true) ∧ ∃ i, t i = false := by
  classical
  by_cases hall : ∀ i, present i
  · exact ⟨s, fun _ _ => rfl, hfull hall⟩
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    have hnt : ∃ a b : I, a ≠ b :=
      Fintype.one_lt_card_iff.mp (show 1 < Fintype.card I by omega)
    have : Nontrivial I := ⟨hnt⟩
    obtain ⟨j, hjr⟩ := exists_ne r
    let t : I → Bool := fun i => if i = r then !(s j) else s i
    refine ⟨t, ?_, ?_⟩
    · intro i hi
      have hir : i ≠ r := by intro h; subst i; exact hr hi
      simp [t, hir]
    · cases hj : s j with
      | false => exact ⟨⟨r, by simp [t, hj]⟩, ⟨j, by simp [t, hjr, hj]⟩⟩
      | true => exact ⟨⟨j, by simp [t, hjr, hj]⟩, ⟨r, by simp [t, hj]⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Fill columns independently, keeping every actual root incidence and
obtaining the column-split hypothesis needed by the fractional certificate. -/
theorem exists_filled_columns
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hmax : MaximumHostSwitchClique G f p K g)
    (hsize : 2 ≤ K.card) :
    ∃ s : K → V → Bool,
      (∀ (i : K) x, G.Adj i.val x → s i x = switched f g i.val x) ∧
      ∀ x, p x = true → (∃ i, s i x = true) ∧ ∃ i, s i x = false := by
  classical
  have hsize' : 2 ≤ Fintype.card K := by simpa using hsize
  have hcol (x : V) : ∃ t : K → Bool,
      (∀ i : K, G.Adj i.val x → t i = switched f g i.val x) ∧
      (p x = true → (∃ i, t i = true) ∧ ∃ i, t i = false) := by
    by_cases hpx : p x = true
    · obtain ⟨t, ht, hsplit⟩ := fill_column_with_both_signs
        (fun i : K => switched f g i.val x) (fun i : K => G.Adj i.val x) hsize' (by
          intro hfull
          have hnonconstant (c : Bool) :
              ¬ (∀ i : K, switched f g i.val x = c) := by
            intro hc
            exact maximum_host_no_constant_column G f p K g hsym hmax x hpx
              (fun i hi => hfull ⟨i, hi⟩) c (fun i hi => hc ⟨i, hi⟩)
          constructor
          · by_contra ht
            apply hnonconstant false
            intro i
            cases h : switched f g i.val x with
            | false => rfl
            | true => exact False.elim (ht ⟨i, h⟩)
          · by_contra hf
            apply hnonconstant true
            intro i
            cases h : switched f g i.val x with
            | false => exact False.elim (hf ⟨i, h⟩)
            | true => rfl)
      exact ⟨t, ht, fun _ => hsplit⟩
    · exact ⟨fun i => switched f g i.val x, fun _ _ => rfl,
        fun hp => False.elim (hpx hp)⟩
  choose t ht hsplit using hcol
  exact ⟨fun i x => t x i, fun i x hx => ht x i hx, hsplit⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- A negative signed triangle consisting of actual host edges supplies the
initial size-three clique required by the finite maximization. -/
theorem negative_host_triangle_seed
    (f : V → V → Bool) (p : V → Bool) (hsym : ∀ i j, f i j = f j i)
    (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true)
    (hnegative : signTriangle (f a b) (f a c) (f b c) = true) :
    HostSwitchClique G f p {a, b, c} (triangleSwitch f a) := by
  refine ⟨negative_triangle_seed f p hsym a b c hab.ne hac.ne hbc.ne
    hpa hpb hpc hnegative, ?_⟩
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  intro i hi j hj hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;> aesop

/-- Only the two closed missing neighbourhoods are charged for completing a
row. Its actual common-neighbour values retain the original bad-codegree cap. -/
theorem filled_row_sum_le
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (u v : V) (huv : G.Adj u v) (R : V → ℚ)
    (hupper : ∀ x, R x ≤ 1)
    (hagree : ∀ x, G.Adj u x → G.Adj v x → R x = signedRow f p u v x) :
    (∑ x, R x) ≤ (h.M : ℚ) + 2 * h.D := by
  have hpoint (x : V) : R x ≤
      (if x ∈ badNeighbors G f p u v then (1 : ℚ) else 0) +
      (if x ∈ closedMissing G u then 1 else 0) +
      (if x ∈ closedMissing G v then 1 else 0) := by
    by_cases hu : G.Adj u x
    · by_cases hv : G.Adj v x
      · rw [hagree x hu hv]
        simp [signedRow, bit, badBit, hu, hv]
      · simpa [hu, hv] using hupper x
    · by_cases hv : G.Adj v x
      · simpa [hu, hv] using hupper x
      · simp only [mem_badNeighbors, hu, false_and, ite_false, mem_closedMissing,
          not_false_eq_true, ite_true, hv]
        linarith [hupper x]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib] at hs
  have hsum (s : Finset V) : (∑ x : V, if x ∈ s then (1 : ℚ) else 0) = s.card := by
    simp
  rw [hsum, hsum, hsum] at hs
  have hb : ((badNeighbors G f p u v).card : ℚ) ≤ h.M := by exact_mod_cast h.bad u v huv
  have hu : ((closedMissing G u).card : ℚ) ≤ h.D := by exact_mod_cast h.missing u
  have hv : ((closedMissing G v).card : ℚ) ≤ h.D := by exact_mod_cast h.missing v
  linarith

/-- Rational uniform weights over the actual vertex set. -/
def uniformWeight (_x : V) : ℚ := (Fintype.card V : ℚ)⁻¹

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem uniformWeight_nonneg (x : V) : 0 ≤ uniformWeight x := by
  unfold uniformWeight
  positivity

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem uniformWeight_sum (hn : 0 < Fintype.card V) :
    (∑ x : V, uniformWeight x) = 1 := by
  have hn' : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [uniformWeight, hn']

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem uniformWeight_pairing (R : V → ℚ) :
    (∑ x, uniformWeight x * R x) = (∑ x, R x) / Fintype.card V := by
  unfold uniformWeight
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_bit_eq_card (p : V → Bool) :
    (∑ x, bit (p x)) = ((Finset.univ.filter fun x => p x = true).card : ℚ) := by
  simp [bit]

omit [DecidableEq V] in
/-- The strict mixed region makes the uniformly normalized row budget less
than one third, with the endpoint loss counted exactly as `2 * D`. -/
theorem budget_lt_third
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    ((h.M : ℚ) + 2 * h.D) / Fintype.card V < (1 : ℚ) / 3 := by
  have hn : 0 < (Fintype.card V : ℚ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  apply (div_lt_iff₀ hn).2
  have hr : 3 * (h.M : ℚ) + 6 * h.D < Fintype.card V := by exact_mod_cast hregion
  linarith

/-- A maximum actual antibalanced clique would force a forbidden heavy
filled row or a heavy parity class, contradicting the actual host budgets. -/
theorem no_large_host_switch_clique
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (K₀ : Finset V) (g₀ : V → Bool) (hseed : HostSwitchClique G f p K₀ g₀)
    (hsize : 3 ≤ K₀.card) : False := by
  classical
  obtain ⟨K, g, hcard, hmax⟩ := exists_maximum_host_switch_clique G f p K₀ g₀ hseed
  have hKsize : 3 ≤ K.card := hsize.trans hcard
  obtain ⟨s, hagree, hsplit⟩ := exists_filled_columns G f p K g h.symmetric hmax (by omega)
  have hKcard : 3 ≤ Fintype.card K := by simpa using hKsize
  have hn : 0 < Fintype.card V := by omega
  have hnQ : 0 < (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hbudget := budget_lt_third G f p h hregion
  rcases antibalanced_root_columns_heavy s p uniformWeight hKcard uniformWeight_nonneg
    (uniformWeight_sum hn) hsplit with hheavy | ⟨r, hr⟩
  · rw [uniformWeight_pairing, sum_bit_eq_card] at hheavy
    have hm : ((Finset.univ.filter fun x => p x = true).card : ℚ) ≤
        (h.M : ℚ) + 2 * h.D := by exact_mod_cast hminority
    have hle := div_le_div_of_nonneg_right hm (le_of_lt hnQ)
    exact (not_le_of_gt hbudget) (hheavy.trans hle)
  · have hpi : p r.1 = true := hmax.1.1.1 _ r.1.property
    have hpj : p r.2.1 = true := hmax.1.1.1 _ r.2.1.property
    have hij : (r.1 : V) ≠ (r.2.1 : V) := by
      intro heq
      exact r.2.2 (Subtype.ext heq.symm)
    have hedge : G.Adj r.1 r.2.1 := hmax.1.2 _ r.1.property _ r.2.1.property hij
    have hnegative : switched f g r.1 r.2.1 = true :=
      hmax.1.1.2 _ r.1.property _ r.2.1.property hij
    have hbound := filled_row_sum_le G f p h r.1 r.2.1 hedge
      (antibalancedRootRows s p r) (by
        intro x
        unfold antibalancedRootRows
        cases p x <;> cases s r.1 x <;> cases s r.2.1 x <;> norm_num [bit]) (by
        intro x hix hjx
        calc
          antibalancedRootRows s p r x = signedRow (switched f g) p r.1 r.2.1 x := by
            unfold antibalancedRootRows signedRow
            rw [hnegative, hpi, hpj, hagree r.1 x hix, hagree r.2.1 x hjx]
            exact (antibalanced_row_identity _ _ _).symm
          _ = signedRow f p r.1 r.2.1 x := switched_row_eq f g p _ _ x)
    unfold rowLoad at hr
    rw [uniformWeight_pairing] at hr
    have hle := div_le_div_of_nonneg_right hbound (le_of_lt hnQ)
    exact (not_le_of_gt hbudget) (hr.trans hle)

/-- The actual parity-one subgraph has no negative signed triangle under
the mixed region and the minority mass bound. No absent pair is constrained. -/
theorem minority_actual_triangles_positive
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true) :
    signTriangle (f a b) (f a c) (f b c) = false := by
  cases hnegative : signTriangle (f a b) (f a c) (f b c) with
  | false => rfl
  | true =>
      apply False.elim
      apply no_large_host_switch_clique G f p h hregion hminority
        {a, b, c} (triangleSwitch f a)
        (negative_host_triangle_seed G f p h.symmetric a b c hab hac hbc hpa hpb hpc hnegative)
      simp [hab.ne, hac.ne, hbc.ne]

/-- A three-row cover of actual common neighbours already contradicts the
weaker inequality `3 * M + 3 * D < n`. This helper charges each absent root
incidence once and uses only actual bad-neighbour sets. -/
theorem no_commonThree_bad_cover
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 3 * h.D < Fintype.card V)
    (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hcover : ∀ x, G.Adj a x → G.Adj b x → G.Adj c x →
      badBit f p a b x = true ∨ badBit f p a c x = true ∨ badBit f p b c x = true) :
    False := by
  have hsub : commonThree G a b c ⊆
      (badNeighbors G f p a b ∪ badNeighbors G f p a c) ∪ badNeighbors G f p b c := by
    intro x hx
    obtain ⟨hax, hbx, hcx⟩ := (mem_commonThree G a b c x).mp hx
    rcases hcover x hax hbx hcx with hx | hx | hx
    · simp [hax, hbx, hx]
    · simp [hax, hcx, hx]
    · simp [hbx, hcx, hx]
  have hcard := Finset.card_le_card hsub
  have hc₁ := Finset.card_union_le (badNeighbors G f p a b) (badNeighbors G f p a c)
  have hc₂ := Finset.card_union_le
    (badNeighbors G f p a b ∪ badNeighbors G f p a c) (badNeighbors G f p b c)
  have hb₁ := h.bad a b hab
  have hb₂ := h.bad a c hac
  have hb₃ := h.bad b c hbc
  have hlower := commonThree_card_lower G h a b c
  omega

/-- Actual minority edges have the oriented twin equation: their row-product
constant is the sign of the edge itself. -/
theorem minority_edge_rowProduct_eq
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (u v : V) (huv : G.Adj u v) (hpu : p u = true) (hpv : p v = true)
    (x : V) (hx : x ∈ commonNeighbors G u v) :
    rowProduct f u v x = f u v := by
  obtain ⟨hux, hvx⟩ := (mem_commonNeighbors G u v x).mp hx
  by_contra hne
  have hnegative : signTriangle (f u v) (f u x) (f v x) = true := by
    unfold rowProduct at hne
    have hid : ∀ a b c : Bool, Bool.xor b c ≠ a → signTriangle a b c = true := by decide
    exact hid _ _ _ hne
  have hpx : p x = false := by
    cases hp : p x with
    | false => rfl
    | true =>
        have hpositive := minority_actual_triangles_positive G f p h hregion hminority
          u v x huv hux hvx hpu hpv hp
        rw [hpositive] at hnegative
        contradiction
  apply no_commonThree_bad_cover G f p h (by omega) u v x huv hux hvx
  intro y huy hvy hxy
  have hbalanced : p y = true → signTriangle (f u v) (f u y) (f v y) = false := by
    intro hpy
    exact minority_actual_triangles_positive G f p h hregion hminority
      u v y huv huy hvy hpu hpv hpy
  simpa only [badBit, hpu, hpv, hpx] using
    balanced_minority_three_rows (f u v) (f u x) (f v x) (f u y) (f v y) (f x y)
      (p y) hnegative hbalanced

/-- Every actual edge inside the parity-one class is a twin edge. -/
theorem minority_actual_edge_twin
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (u v : V) (huv : G.Adj u v) (hpu : p u = true) (hpv : p v = true) :
    Twin G f p u v :=
  ⟨hpu.trans hpv.symm, f u v,
    minority_edge_rowProduct_eq G f p h hregion hminority u v huv hpu hpv⟩

/-- A class larger than two closed missing neighbourhoods contains a common
actual neighbour of every pair of vertices, including repeated vertices. -/
theorem minority_common_neighbor
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hlarge : 2 * h.D < (Finset.univ.filter fun x => p x = true).card)
    (u v : V) :
    ∃ x, p x = true ∧ G.Adj u x ∧ G.Adj v x := by
  let A := Finset.univ.filter fun x => p x = true
  have hmissing : (closedMissing G u ∪ closedMissing G v).card ≤ 2 * h.D := by
    have hc := Finset.card_union_le (closedMissing G u) (closedMissing G v)
    have hu := h.missing u
    have hv := h.missing v
    omega
  have hlt : (closedMissing G u ∪ closedMissing G v).card < A.card :=
    lt_of_le_of_lt hmissing hlarge
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hpx : p x = true := by simpa [A] using hx
  have hadj : G.Adj u x ∧ G.Adj v x := by
    simpa only [Finset.mem_union, mem_closedMissing, not_or, not_not] using hnot
  exact ⟨x, hpx, hadj⟩

/-- Connectivity through the large minority class propagates the local
twin equations. The concrete mixed-host transitivity theorem can be supplied
without any further geometry of the missing pairs. -/
theorem minority_one_twin_class_of_transitive
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (Finset.univ.filter fun x => p x = true).card)
    (htrans : ∀ u v w, Twin G f p u v → Twin G f p v w → Twin G f p u w)
    (u v : V) (hpu : p u = true) (hpv : p v = true) :
    Twin G f p u v := by
  obtain ⟨x, hpx, hux, hvx⟩ := minority_common_neighbor G f p h hlarge u v
  exact htrans u x v
    (minority_actual_edge_twin G f p h hregion hminority u x hux hpu hpx)
    (minority_actual_edge_twin G f p h hregion hminority x v hvx.symm hpx hpv)

/-- The entire minority is one twin class, with transitivity proved from
the actual host data rather than added as a structural assumption. -/
theorem minority_one_twin_class
    (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (Finset.univ.filter fun x => p x = true).card)
    (u v : V) (hpu : p u = true) (hpv : p v = true) :
    Twin G f p u v :=
  minority_one_twin_class_of_transitive G f p h hregion hminority hlarge
    (fun _ _ _ huv hvw => DLP.S10Twins.twin_trans G f p h hregion huv hvw) u v hpu hpv

end DLP.S10MixedCover
