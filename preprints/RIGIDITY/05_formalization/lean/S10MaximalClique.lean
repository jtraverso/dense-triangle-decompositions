/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S10FractionalCover

@[expose] public section

/-!
# S10: extracting the antibalanced certificate from a maximal signed clique

The witnesses of both signs on each minority column are proved from finite
maximality and a switching extension. They are not assumed as a surrogate
for the original geometric problem. This module treats the negative-triangle
minority branch, not the whole non-Lee quotient classification or mixed host.
-/

noncomputable section
open Finset DLP.S10FractionalCover

namespace DLP.S10MaximalClique

variable {V : Type*} [DecidableEq V]

/-- Switching a symmetric binary sign matrix by vertex signs. -/
def switched (f : V → V → Bool) (g : V → Bool) (i j : V) : Bool :=
  Bool.xor (Bool.xor (g i) (f i j)) (g j)

omit [DecidableEq V] in
theorem switched_symmetric (f : V → V → Bool) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (i j : V) :
    switched f g i j = switched f g j i := by
  unfold switched
  rw [hsym j i]
  cases g i <;> cases g j <;> cases f i j <;> rfl

omit [DecidableEq V] in
theorem switched_diagonal (f : V → V → Bool) (g : V → Bool)
    (hdiag : ∀ i, f i i = false) (i : V) : switched f g i i = false := by
  unfold switched
  rw [hdiag i]
  cases g i <;> rfl

/-- A parity-one set whose switched off-diagonal signs are all negative. -/
def SwitchClique (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool) : Prop :=
  (∀ i ∈ K, p i = true) ∧
    ∀ i ∈ K, ∀ j ∈ K, i ≠ j → switched f g i j = true

/-- Maximum cardinality is taken over both the vertex set and its switch. -/
def MaximumSwitchClique (f : V → V → Bool) (p : V → Bool)
    (K : Finset V) (g : V → Bool) : Prop :=
  SwitchClique f p K g ∧
    ∀ L h, SwitchClique f p L h → L.card ≤ K.card

/-- Finite maximization supplies a largest switched clique from any seed. -/
theorem exists_maximum_switch_clique [Fintype V]
    (f : V → V → Bool) (p : V → Bool) (K₀ : Finset V) (g₀ : V → Bool)
    (hseed : SwitchClique f p K₀ g₀) :
    ∃ K g, K₀.card ≤ K.card ∧ MaximumSwitchClique f p K g := by
  classical
  let candidates : Finset (Finset V × (V → Bool)) :=
    Finset.univ.filter (fun z => SwitchClique f p z.1 z.2)
  have hmem : (K₀, g₀) ∈ candidates := by simp [candidates, hseed]
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image candidates
    (fun z => z.1.card) ⟨(K₀, g₀), hmem⟩
  refine ⟨z.1, z.2, hmax (K₀, g₀) hmem, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hz).2
  · intro L h hclique
    apply hmax (L, h)
    simp [candidates, hclique]

/-- Change only the switch at x, to make a constant column c negative. -/
def extendSwitch (g : V → Bool) (x : V) (c : Bool) (v : V) : Bool :=
  if v = x then Bool.xor (g v) (!c) else g v

theorem switched_extend_away (f : V → V → Bool) (g : V → Bool)
    (x : V) (c : Bool) {i j : V} (hi : i ≠ x) (hj : j ≠ x) :
    switched f (extendSwitch g x c) i j = switched f g i j := by
  simp [switched, extendSwitch, hi, hj]

theorem switched_extend_column (f : V → V → Bool) (g : V → Bool)
    (x : V) (c : Bool) {i : V} (hi : i ≠ x) :
    switched f (extendSwitch g x c) i x = Bool.xor (switched f g i x) (!c) := by
  simp only [switched, extendSwitch, ite_eq_right hi, ite_true]
  simp only [Bool.xor_assoc]

/-- A constant minority column outside the clique can be appended after
changing just one switch sign. -/
theorem extend_constant_column
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hK : SwitchClique f p K g)
    (x : V) (hx : x ∉ K) (hpx : p x = true) (c : Bool)
    (hconstant : ∀ i ∈ K, switched f g i x = c) :
    SwitchClique f p (insert x K) (extendSwitch g x c) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hpx
    · exact hK.1 i hi
  · intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hix | hi
    · subst i
      have hjK : j ∈ K := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hij)
      rw [switched_symmetric f (extendSwitch g x c) hsym x j]
      rw [switched_extend_column f g x c (Ne.symm hij), hconstant j hjK]
      cases c <;> rfl
    · rcases Finset.mem_insert.mp hj with hjx | hj
      · subst j
        rw [switched_extend_column f g x c hij, hconstant i hi]
        cases c <;> rfl
      · have hi' : i ≠ x := by intro h; subst i; exact hx hi
        have hj' : j ≠ x := by intro h; subst j; exact hx hj
        rw [switched_extend_away f g x c hi' hj']
        exact hK.2 i hi j hj hij

/-- Maximal cardinality excludes every constant column outside K. -/
theorem maximum_no_constant_column
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hmax : MaximumSwitchClique f p K g)
    (x : V) (hx : x ∉ K) (hpx : p x = true) (c : Bool) :
    ¬ (∀ i ∈ K, switched f g i x = c) := by
  intro hconstant
  have hnew := extend_constant_column f p K g hsym hmax.1 x hx hpx c hconstant
  have hcard := hmax.2 (insert x K) (extendSwitch g x c) hnew
  rw [Finset.card_insert_of_notMem hx] at hcard
  omega

/-- Every minority column has both signs on a maximum clique of size at
least two. Root columns use their positive diagonal and negative clique edge;
outside columns use the actual extension contradiction. -/
theorem maximum_clique_column_both_signs
    (f : V → V → Bool) (p : V → Bool) (K : Finset V) (g : V → Bool)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = false)
    (hmax : MaximumSwitchClique f p K g) (hsize : 2 ≤ K.card)
    (x : V) (hpx : p x = true) :
    (∃ i ∈ K, switched f g i x = true) ∧
      ∃ i ∈ K, switched f g i x = false := by
  classical
  by_cases hx : x ∈ K
  · have hex : ∃ j ∈ K, j ≠ x := by
      by_contra h
      have hsub : K ⊆ {x} := by
        intro j hj
        simp only [Finset.mem_singleton]
        by_contra hne
        exact h ⟨j, hj, hne⟩
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    obtain ⟨j, hj, hjx⟩ := hex
    exact ⟨⟨j, hj, hmax.1.2 j hj x hx hjx⟩,
      ⟨x, hx, switched_diagonal f g hdiag x⟩⟩
  · by_cases ht : ∃ i ∈ K, switched f g i x = true
    · refine ⟨ht, ?_⟩
      by_contra hf
      apply maximum_no_constant_column f p K g hsym hmax x hx hpx true
      intro i hi
      cases h : switched f g i x with
      | false => exact False.elim (hf ⟨i, hi, h⟩)
      | true => rfl
    · exfalso
      apply maximum_no_constant_column f p K g hsym hmax x hx hpx false
      intro i hi
      cases h : switched f g i x with
      | false => rfl
      | true => exact False.elim (ht ⟨i, hi, h⟩)

omit [DecidableEq V] in
theorem sign_triangle_switch_identity (a b c u v w : Bool) :
    signTriangle (Bool.xor (Bool.xor u a) v)
      (Bool.xor (Bool.xor u b) w) (Bool.xor (Bool.xor v c) w) =
        signTriangle a b c := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> rfl

omit [DecidableEq V] in
theorem switched_row_eq (f : V → V → Bool) (g p : V → Bool) (i j x : V) :
    signedRow (switched f g) p i j x = signedRow f p i j x := by
  unfold signedRow triangleBit switched
  rw [sign_triangle_switch_identity]

omit [DecidableEq V] in
theorem antibalanced_row_identity (a b p : Bool) :
    bit (triangleBit true a b true true p) =
      if p then bit (Bool.xor a b) else bit (!(Bool.xor a b)) := by
  cases a <;> cases b <;> cases p <;> rfl

/-- A genuine switched-clique seed of size at least three gives a heavy
original pair row or a heavy diagonal. The column-split condition is derived
by maximizing the switched clique and is not an input assumption. -/
theorem heavy_row_of_switch_clique_seed [Fintype V]
    (f : V → V → Bool) (p : V → Bool) (w : V → ℚ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = false)
    (K₀ : Finset V) (g₀ : V → Bool)
    (hseed : SwitchClique f p K₀ g₀) (hsize : 3 ≤ K₀.card)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ i j, p i = true ∧ p j = true ∧ i ≠ j ∧
        (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i j x := by
  classical
  obtain ⟨K, g, hcard, hmax⟩ := exists_maximum_switch_clique f p K₀ g₀ hseed
  have hKsize : 3 ≤ K.card := hsize.trans hcard
  let s : K → V → Bool := fun i x => switched f g i x
  have hsplit : ∀ x, p x = true →
      (∃ i : K, s i x = true) ∧ (∃ i : K, s i x = false) := by
    intro x hpx
    obtain ⟨⟨i, hi, hit⟩, ⟨j, hj, hjf⟩⟩ :=
      maximum_clique_column_both_signs f p K g hsym hdiag hmax (by omega) x hpx
    exact ⟨⟨⟨i, hi⟩, hit⟩, ⟨⟨j, hj⟩, hjf⟩⟩
  have hKcard : 3 ≤ Fintype.card K := by simpa using hKsize
  rcases antibalanced_root_columns_heavy s p w hKcard hw hw_sum hsplit with
    hheavy | ⟨r, hr⟩
  · exact Or.inl hheavy
  · right
    have hpi : p r.1 = true := hmax.1.1 _ r.1.property
    have hpj : p r.2.1 = true := hmax.1.1 _ r.2.1.property
    have hij : (r.1 : V) ≠ (r.2.1 : V) := by
      intro h
      apply r.2.2
      exact Subtype.ext h.symm
    refine ⟨r.1, r.2.1, hpi, hpj, hij, ?_⟩
    have hnegative : switched f g r.1 r.2.1 = true :=
      hmax.1.2 _ r.1.property _ r.2.1.property hij
    have hrow : ∀ x, antibalancedRootRows s p r x = signedRow f p r.1 r.2.1 x := by
      intro x
      calc
        antibalancedRootRows s p r x = signedRow (switched f g) p r.1 r.2.1 x := by
          unfold antibalancedRootRows signedRow
          rw [hnegative, hpi, hpj]
          exact (antibalanced_row_identity (s r.1 x) (s r.2.1 x) (p x)).symm
        _ = signedRow f p r.1 r.2.1 x := switched_row_eq f g p _ _ x
    simpa only [rowLoad, hrow] using hr

/-- Standard switch placing one chosen root at switch sign zero. -/
def triangleSwitch (f : V → V → Bool) (a : V) (v : V) : Bool :=
  if v = a then false else !(f a v)

omit [DecidableEq V] in
theorem negative_triangle_switch_identity (a b c : Bool)
    (h : signTriangle a b c = true) :
    Bool.xor (Bool.xor (!a) c) (!b) = true := by
  cases a <;> cases b <;> cases c <;> simp_all [signTriangle]

/-- A negative signed triangle in the parity-one set is a real size-three
switched-clique seed. -/
theorem negative_triangle_seed
    (f : V → V → Bool) (p : V → Bool)
    (hsym : ∀ i j, f i j = f j i)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true)
    (hnegative : signTriangle (f a b) (f a c) (f b c) = true) :
    SwitchClique f p {a, b, c} (triangleSwitch f a) := by
  let g := triangleSwitch f a
  have hab' : switched f g a b = true := by
    dsimp [switched, g, triangleSwitch]
    simp only [ite_true, ite_eq_right (Ne.symm hab)]
    cases f a b <;> rfl
  have hac' : switched f g a c = true := by
    dsimp [switched, g, triangleSwitch]
    simp only [ite_true, ite_eq_right (Ne.symm hac)]
    cases f a c <;> rfl
  have hbc' : switched f g b c = true := by
    dsimp [switched, g, triangleSwitch]
    simp only [ite_eq_right (Ne.symm hab), ite_eq_right (Ne.symm hac)]
    exact negative_triangle_switch_identity _ _ _ hnegative
  have hba' := (switched_symmetric f g hsym b a).trans hab'
  have hca' := (switched_symmetric f g hsym c a).trans hac'
  have hcb' := (switched_symmetric f g hsym c b).trans hbc'
  constructor
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl <;> aesop

/-- Complete formal negative-minority-triangle branch of the S10 weighted
exclusion: a true geometric triangle generates the heavy-row certificate. -/
theorem heavy_row_of_negative_minority_triangle [Fintype V]
    (f : V → V → Bool) (p : V → Bool) (w : V → ℚ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = false)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true)
    (hnegative : signTriangle (f a b) (f a c) (f b c) = true)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ i j, p i = true ∧ p j = true ∧ i ≠ j ∧
        (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i j x := by
  apply heavy_row_of_switch_clique_seed f p w hsym hdiag
    {a, b, c} (triangleSwitch f a)
    (negative_triangle_seed f p hsym a b c hab hac hbc hpa hpb hpc hnegative)
  · simp [hab, hac, hbc]
  · exact hw
  · exact hw_sum

/-- Under the strict one-third load bound, the parity-one signed subgraph is
balanced. Repeated roots are included, using symmetry and the zero diagonal. -/
theorem minority_triangles_positive_of_strict_loads [Fintype V]
    (f : V → V → Bool) (p : V → Bool) (w : V → ℚ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = false)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hparity : (∑ x, w x * bit (p x)) < (1 : ℚ) / 3)
    (hrows : ∀ i j, p i = true → p j = true → i ≠ j →
      (∑ x, w x * signedRow f p i j x) < (1 : ℚ) / 3)
    (a b c : V) (hpa : p a = true) (hpb : p b = true) (hpc : p c = true) :
    signTriangle (f a b) (f a c) (f b c) = false := by
  by_cases hab : a = b
  · subst b
    rw [hdiag a]
    cases f a c <;> rfl
  by_cases hac : a = c
  · subst c
    rw [hdiag a, hsym b a]
    cases f a b <;> rfl
  by_cases hbc : b = c
  · subst c
    rw [hdiag b]
    cases f a b <;> rfl
  cases hnegative : signTriangle (f a b) (f a c) (f b c) with
  | false => rfl
  | true =>
      rcases heavy_row_of_negative_minority_triangle f p w hsym hdiag
        a b c hab hac hbc hpa hpb hpc hnegative hw hw_sum with h | h
      · exact False.elim ((not_le_of_gt hparity) h)
      · obtain ⟨i, j, hpi, hpj, hij, hheavy⟩ := h
        exact False.elim ((not_le_of_gt (hrows i j hpi hpj hij)) hheavy)

end DLP.S10MaximalClique
