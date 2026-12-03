import ThreeBlockRecordCertificateMath
import RequestProject.TypedTriangle.Packing

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

variable {V C I : Type*} [Fintype V]

noncomputable def recordTinyFaces (cell : V → C) (D : Finset (Finset V)) (b : ℕ) :
    Finset (Finset V) := D.filter (fun T => (recordTypeFaces cell D (T.image cell)).card < b)

noncomputable def recordTypeCenter (cell : V → C) (D : Finset (Finset V))
    (c : C) (j : Finset C) : ℝ :=
  if c ∈ j then (recordTypeFaces cell D j).card / ((recordCell cell c).card : ℝ) else 0

omit [Fintype V] in
theorem record_tiny_card [Fintype C] (cell : V → C) (D : Finset (Finset V)) (b : ℕ) :
    (recordTinyFaces cell D b).card ≤ b * Fintype.card (Finset C) := by
  let P := recordTinyFaces cell D b
  let kind (T : Finset V) := T.image cell
  have hSplit : ∑ j : Finset C, ((P.filter (fun T => kind T = j)).card) = P.card := by
    simpa using sum_fiberwise_of_maps_to' (s := P) (t := (univ : Finset (Finset C)))
      (g := kind) (fun _ _ => mem_univ _) (fun _ => (1 : ℕ))
  rw [show recordTinyFaces cell D b = P from rfl, ← hSplit]
  calc
    _ ≤ ∑ _ : Finset C, b := by
      apply sum_le_sum
      intro j _
      by_cases h : (recordTypeFaces cell D j).card < b
      · have hSub : P.filter (fun T => kind T = j) ⊆ recordTypeFaces cell D j := by
          intro T ht
          obtain ⟨ht,hj⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hj⟩
        exact (card_le_card hSub).trans h.le
      · have he : P.filter (fun T => kind T = j) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro T hT
          obtain ⟨hP,hj⟩ := mem_filter.mp hT
          exact h (by simpa only [← hj] using (mem_filter.mp hP).2)
        simp [he]
    _ = _ := by simp [Nat.mul_comm]

universe u

/-- A decomposition supplies the degree and diagram conditions in the
integer test. Width depends only on the type alphabet and the tiny
threshold. Each unnamed cell has boundedly many nonempty record groups. -/
theorem record_certificate_of_decomposition {C I : Type*} [Fintype C] :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] (H : Host V I) (F : Set (Multiset I))
      (D : Finset (Finset V)) (hD : IsDecomposition H F (edges H) D)
      (cell : V → C) (adj : C → C → Bool) (_hNoLoop : ∀ c, adj c c = false)
      (_hAdj : ∀ a b, H.G.Adj a b ↔ adj (cell a) (cell b) = true) (b : ℕ),
      let W := (3 * b * Fintype.card (Finset C) + 1) * B
      let tiny := recordTinyFaces cell D b
      ∃ A : RecordEdgeLabeling cell adj recordTriangleThrough,
        (∀ a j, 0 ≤ A.degrees a j) ∧
        (∀ a j, cell a ∉ j → A.degrees a j = 0) ∧
        (∀ a j, |(A.degrees a j : ℝ) - recordTypeCenter cell D (cell a) j| ≤ (W : ℝ)) ∧
        (∀ a j, (recordTypeFaces cell D j).card < b →
          A.degrees a j = recordInitialDegree cell tiny a j) ∧
        (∀ a c, adj (cell a) c = true →
          (∑ j ∈ (univ : Finset (Finset C)).filter (fun j => recordTriangleThrough (cell a) c j),
            A.degrees a j) = (recordCell cell c).card) ∧
        (∀ c j, c ∈ j → (∑ a ∈ recordCell cell c, A.degrees a j) = (recordTypeFaces cell D j).card) ∧
        (∀ c (named : Finset V), ((recordCell cell c \ named).image A.degrees).card ≤
          (2 * W + 1) ^ Fintype.card (Finset C)) := by
  obtain ⟨B,hB⟩ := record_balance_uniform_nonnegative.{u} (C := C) (L := Finset C)
  refine ⟨B,?_⟩
  intro V _ H F D hD cell adj hNoLoop hAdj b
  dsimp only
  let W := (3 * b * Fintype.card (Finset C) + 1) * B
  let tiny := recordTinyFaces cell D b
  let diagram := tiny.biUnion triEdges
  obtain ⟨A,hLabel,hDegree,hInitial⟩ :=
    record_labeling_of_decomposition hD cell adj hNoLoop hAdj
  obtain ⟨P,hDiagram,hNonneg,hZero,hTotal,hWidth⟩ :=
    hB recordTriangleThrough cell adj hNoLoop diagram A hInitial
  have hTinyD : tiny ⊆ D := filter_subset _ _
  have hDiagramCard : diagram.card = 3 * tiny.card := by
    have hDisjoint : (tiny : Set (Finset V)).PairwiseDisjoint triEdges := by
      intro S hS T hT hne
      exact hD.2.1 (hTinyD hS) (hTinyD hT) hne
    change (tiny.biUnion triEdges).card = _
    rw [card_biUnion hDisjoint]
    rw [sum_congr rfl (fun T ht => card_triEdges_three (hD.1 T (hTinyD ht)).1)]
    simp [Nat.mul_comm]
  have hWN : (diagram.card + 1) * B ≤ W := by
    have h := Nat.mul_le_mul_left 3 (record_tiny_card cell D b)
    rw [← Nat.mul_assoc] at h
    rw [hDiagramCard]
    exact Nat.mul_le_mul_right B (Nat.add_le_add_right h 1)
  have hW : (((diagram.card + 1) * B : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWN
  have hMissing (a : V) (j : Finset C) (hj : cell a ∉ j) :
      ¬∃ c, recordTriangleThrough (cell a) c j = true := by
    rintro ⟨c,hc⟩
    simp only [recordTriangleThrough,decide_eq_true_eq] at hc
    exact hj hc.2.1
  have hWide (a : V) (j : Finset C) :
      |(P.degrees a j : ℝ) - recordTypeCenter cell D (cell a) j| ≤ (W : ℝ) := by
    by_cases hj : cell a ∈ j
    · have hMass : (∑ v ∈ recordCell cell (cell a), (A.degrees v j : ℝ)) =
          ((recordTypeFaces cell D j).card : ℝ) := by
        simp only [hDegree]
        exact_mod_cast (record_initial_type_total hD.1 cell adj hNoLoop hAdj hj)
      simpa only [recordTypeCenter,ite_eq_left hj,hMass] using (hWidth a j).trans hW
    · simp only [recordTypeCenter,ite_eq_right hj,hZero a j (hMissing a j hj),
        Int.cast_zero,sub_zero,abs_zero]
      exact Nat.cast_nonneg _
  refine ⟨P,hNonneg,fun a j hj => hZero a j (hMissing a j hj),hWide,?_,
    fun a c hc => record_row_pair_demand P a c hc,?_,?_⟩
  · intro a j hj
    have hEq : recordTypeFaces cell tiny j = recordTypeFaces cell D j := by
      ext T
      constructor
      · intro h
        obtain ⟨ht,hTj⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hTinyD ht,hTj⟩
      · intro h
        obtain ⟨ht,hTj⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by simpa only [hTj] using hj⟩,hTj⟩
    have hDegreeEq : recordInitialDegree cell tiny a j = recordInitialDegree cell D a j := by
      simp only [recordInitialDegree,hEq]
    rw [hDegreeEq,← hDegree]
    by_cases h : ∃ c, recordTriangleThrough (cell a) c j = true
    · apply record_frozen_type_degrees A P diagram hDiagram hTotal j ?_ a h
      intro a v hn hv
      have hE : s(a,v) ∈ edges H := by
        have hp := (mem_filter.mp hn).2
        simpa [edges] using (hAdj a v).2 hp
      let T := recordOwner D s(a,v)
      have hOwner := recordOwner_spec (hD.exists_mem hE)
      have hTj : T.image cell = j := (hLabel a v).symm.trans hv
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hOwner.1,by simpa only [hTj] using hj⟩,hOwner.2⟩
    · rw [hZero a j h, hInitial a j h]
  · intro c j hc
    rw [hTotal]
    simp only [hDegree]
    exact record_initial_type_total hD.1 cell adj hNoLoop hAdj hc
  · intro c named
    apply record_multiplicity_card (recordCell cell c \ named) P.degrees (recordTypeCenter cell D c) W
    intro a ha j
    have hc := (mem_filter.mp (mem_sdiff.mp ha).1).2
    simpa only [hc] using hWide a j

/-- Grouping the unnamed vertices and keeping each named vertex as a
singleton preserves every cell coordinate of the integer test. -/
theorem record_grouped_cell_sum {R : Type*} (S named : Finset V)
    (record : V → R) (score : R → ℤ) :
    (∑ v ∈ S ∩ named, score (record v)) +
      (∑ r ∈ (S \ named).image record,
        (((S \ named).filter (fun v => record v = r)).card : ℤ) * score r) =
      ∑ v ∈ S, score (record v) := by
  rw [record_multiplicity_totals (S \ named) record score]
  have he : S \ (S ∩ named) = S \ named := by
    ext v
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← he,add_comm]
  exact sum_sdiff inter_subset_left

#print axioms record_grouped_cell_sum


#print axioms record_tiny_card
#print axioms record_certificate_of_decomposition

end DLP.PaperC
