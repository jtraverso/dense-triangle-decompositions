import ThreeBlockRecordDecomposition
import ThreeBlockRecordUniform
import ThreeBlockRecordFrozenType
import ThreeBlockRecordMultiplicity

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

variable {V C I : Type*} [Fintype V]

/-- A triangle of this type has exactly one vertex in each of its cells,
so the cell sum of the initial degree is the total count of the type. -/
theorem record_initial_type_total {H : Host V I} {F : Set (Multiset I)} {D : Finset (Finset V)}
    (hD : ∀ T ∈ D, IsAllowed H F T)
    (cell : V → C) (adj : C → C → Bool) (hNoLoop : ∀ c, adj c c = false)
    (hAdj : ∀ a b, H.G.Adj a b ↔ adj (cell a) (cell b) = true)
    {c : C} {j : Finset C} (hc : c ∈ j) :
    (∑ a ∈ recordCell cell c, recordInitialDegree cell D a j) = (recordTypeFaces cell D j).card := by
  let faces := recordTypeFaces cell D j
  have hDegree (a : V) : recordInitialDegree cell D a j = ∑ T ∈ faces, if a ∈ T then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp [recordInitialDegree,faces]
  simp only [hDegree]
  rw [sum_comm]
  have hOne (T : Finset V) (hT : T ∈ faces) :
      (∑ a ∈ recordCell cell c, if a ∈ T then (1 : ℤ) else 0) = 1 := by
    obtain ⟨hDt,hj⟩ := mem_filter.mp hT
    obtain ⟨a,ha,hac⟩ := mem_image.mp (hj.symm ▸ hc)
    have hUnique (b : V) (hb : b ∈ T) (hbc : cell b = c) : b = a :=
      record_triangle_cell_injective hNoLoop hAdj (hD T hDt) hb ha (hbc.trans hac.symm)
    have hSet : (recordCell cell c).filter (fun b => b ∈ T) = {a} := by
      ext b
      simp only [mem_filter, recordCell, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hbc,hb⟩ => hUnique b hb hbc, fun h => h.symm ▸ ⟨hac,ha⟩⟩
    rw [← sum_filter, hSet, sum_singleton]
  rw [sum_congr rfl hOne]
  simp [faces]

/-- A valid row uses each available edge of a given cell exactly once.
Summing its type equations recovers the full pair demand. -/
theorem record_row_pair_demand [Fintype C]
    {cell : V → C} {adj : C → C → Bool}
    (A : RecordEdgeLabeling cell adj recordTriangleThrough) (a : V) (c : C)
    (hc : adj (cell a) c = true) :
    (∑ j ∈ (univ : Finset (Finset C)).filter (fun j => recordTriangleThrough (cell a) c j),
      A.degrees a j) = (recordCell cell c).card := by
  rw [sum_filter]
  have hRow (j : Finset C) :
      (if recordTriangleThrough (cell a) c j then A.degrees a j else 0) =
        ∑ b ∈ recordNeighbors cell adj a, recordLabelScore (c,j) (cell b) (A.label a b) :=
    A.valid a (c,j)
  simp only [hRow]
  rw [sum_comm]
  have hSum (b : V) :
      (∑ j : Finset C, recordLabelScore (c,j) (cell b) (A.label a b)) =
        if cell b = c then (1 : ℤ) else 0 := by
    unfold recordLabelScore
    rw [sum_eq_single (A.label a b)]
    · simp
    · intro j _ hj
      simp [show ¬ (cell b,A.label a b) = (c,j) from fun h => hj (congrArg Prod.snd h).symm]
    · simp
  simp only [hSum]
  rw [← sum_filter]
  have hSet : (recordNeighbors cell adj a).filter (fun b => cell b = c) = recordCell cell c := by
    ext b
    simp only [recordNeighbors,recordCell,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hc,h⟩⟩
  rw [hSet]
  simp

/-- Grouping by the actual records recovers the number of vertices and
every sum of record coordinates, including sums after excluding names. -/
theorem record_multiplicity_totals {D : Type*} (pool : Finset V) (record : V → D)
    (score : D → ℤ) :
    (∑ r ∈ pool.image record, ((pool.filter (fun a => record a = r)).card : ℤ) * score r) =
      ∑ a ∈ pool, score (record a) := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem record ha)]
  apply sum_congr rfl
  intro r hr
  rw [show (∑ a ∈ pool.filter (fun a => record a = r), score (record a)) =
      ∑ _ ∈ pool.filter (fun a => record a = r), score r from
    sum_congr rfl (fun a ha => congrArg score (mem_filter.mp ha).2)]
  simp [nsmul_eq_mul]

/-- For uniform width, the actual nonempty groups supply a bounded
number of multiplicity variables. -/
theorem record_multiplicity_card [Fintype C] (pool : Finset V) (record : V → Finset C → ℤ)
    (center : Finset C → ℝ) (W : ℕ)
    (hWidth : ∀ a ∈ pool, ∀ j, |(record a j : ℝ) - center j| ≤ (W : ℝ)) :
    (pool.image record).card ≤ (2*W+1) ^ Fintype.card (Finset C) := by
  apply record_band_card (L := Finset C) center W
  intro r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  exact hWidth a ha

#print axioms record_initial_type_total
#print axioms record_row_pair_demand
#print axioms record_multiplicity_totals
#print axioms record_multiplicity_card

end DLP.PaperC
