import ThreeBlockPlacementColumn
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Expand a cell's multiplicity variables on precisely its unnamed
vertices. This uses only the cardinality equation, so the vertex names
in the bounded diagram may already have their prescribed records. -/
theorem record_assign_multiplicities {V R : Type*} (pool : Finset V) (records : Finset R)
    (count : ↥records → ℕ) (hTotal : ∑ r : ↥records, count r = pool.card) :
    ∃ a : ↥pool → ↥records, (∀ r, (univ.filter (fun v => a v = r)).card = count r) ∧
      ∀ score : ↥records → ℤ, (∑ v : ↥pool, score (a v)) = ∑ r : ↥records, (count r : ℤ) * score r := by
  obtain ⟨col,hCol⟩ := placement_column_of_degrees count pool.card hTotal
  have hc : Fintype.card ↥pool = pool.card := Fintype.card_coe pool
  let index : ↥pool ≃ Fin pool.card := Fintype.equivFinOfCardEq hc
  let a (v : ↥pool) := col (index v)
  have hCard (r : ↥records) : (univ.filter (fun v => a v = r)).card = count r := by
    have hIndex : ((univ : Finset (Fin pool.card)).filter (fun i => col i = r)).card = count r := by
      convert hCol r using 1 <;> exact congrArg Finset.card (by ext i; simp only [mem_filter])
    rw [← hIndex]
    refine card_bij (fun v _ => index v) ?_ ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · intro v _ w _ h
      exact index.injective h
    · intro i hi
      refine ⟨index.symm i,mem_filter.mpr ⟨mem_univ _,?_⟩,index.apply_symm_apply i⟩
      simpa only [a,index.apply_symm_apply] using (mem_filter.mp hi).2
  refine ⟨a,hCard,?_⟩
  intro score
  rw [← sum_fiberwise_of_maps_to' (s := (univ : Finset ↥pool)) (t := (univ : Finset ↥records))
    (g := a) (fun _ _ => mem_univ _) score]
  simp only [sum_const,nsmul_eq_mul,hCard]

#print axioms record_assign_multiplicities

/-- Decode the multiplicities on every cell while keeping the records
on the bounded set of named vertices. -/
theorem record_assign_cell_multiplicities {V C R : Type*} [Fintype V]
    (cell : V → C) (named : Finset V) (fixed : V → R)
    (records : C → Finset R) (count : ∀ c, ↥(records c) → ℕ)
    (hTotal : ∀ c, ∑ r : ↥(records c), count c r =
      (univ.filter (fun v => cell v = c ∧ v ∉ named)).card) :
    ∃ decoded : V → R,
      (∀ v ∈ named, decoded v = fixed v) ∧
      (∀ v, v ∉ named → decoded v ∈ records (cell v)) ∧
      ∀ c (score : R → ℤ),
        (∑ v ∈ univ.filter (fun v => cell v = c ∧ v ∉ named), score (decoded v)) =
          ∑ r : ↥(records c), (count c r : ℤ)*score r := by
  let pool (c : C) := (univ : Finset V).filter (fun v => cell v = c ∧ v ∉ named)
  have hOne (c : C) := record_assign_multiplicities (pool c) (records c) (count c) (hTotal c)
  choose assign hCard hSum using hOne
  let decoded (v : V) : R :=
    if h : v ∈ named then fixed v
    else assign (cell v) ⟨v,mem_filter.mpr ⟨mem_univ _,rfl,h⟩⟩
  refine ⟨decoded,fun v hv => by simp [decoded,hv],?_,?_⟩
  · intro v hv
    simpa [decoded,hv] using (assign (cell v) ⟨v,mem_filter.mpr ⟨mem_univ _,rfl,hv⟩⟩).2
  · intro c score
    have hEval (v : V) (k : C) (he : cell v = k) (hv : v ∉ named) :
        decoded v = assign k ⟨v,mem_filter.mpr ⟨mem_univ _,he,hv⟩⟩ := by
      subst k
      simp [decoded,hv]
    have hEq (v : ↥(pool c)) : decoded v = assign c v := by
      obtain ⟨he,hv⟩ := (mem_filter.mp v.2).2
      exact hEval v.1 c he hv
    change (∑ v ∈ pool c, score (decoded v)) = _
    rw [← sum_attach]
    change (∑ v : ↥(pool c), score (decoded v)) = _
    simp only [hEq]
    exact hSum c (fun r => score r)

#print axioms record_assign_cell_multiplicities

/-- Apply the decoder to integer rows. Local row tests survive, and
fixed and unnamed contributions add to the prescribed column totals. -/
theorem record_decode_integer_rows {V C L : Type*} [Fintype V]
    (cell : V → C) (named : Finset V) (fixed : V → L → ℤ)
    (records : C → Finset (L → ℤ)) (count : ∀ c, ↥(records c) → ℕ)
    (valid : C → (L → ℤ) → Prop) (total : C → L → ℤ)
    (hTotal : ∀ c, ∑ r : ↥(records c), count c r =
      (univ.filter (fun v => cell v = c ∧ v ∉ named)).card)
    (hFixed : ∀ v ∈ named, valid (cell v) (fixed v))
    (hValid : ∀ c r, r ∈ records c → valid c r)
    (hCol : ∀ c j,
      (∑ v ∈ named.filter (fun v => cell v = c), fixed v j) +
      (∑ r : ↥(records c), (count c r : ℤ)*r.1 j) = total c j) :
    ∃ decoded : V → L → ℤ, (∀ v ∈ named, decoded v = fixed v) ∧
      (∀ v, valid (cell v) (decoded v)) ∧
      ∀ c j, (∑ v ∈ univ.filter (fun v => cell v = c), decoded v j) = total c j := by
  obtain ⟨decoded,hKeep,hMem,hSum⟩ :=
    record_assign_cell_multiplicities cell named fixed records count hTotal
  refine ⟨decoded,hKeep,?_,?_⟩
  · intro v
    by_cases hv : v ∈ named
    · rw [hKeep v hv]
      exact hFixed v hv
    · exact hValid _ _ (hMem v hv)
  · intro c j
    let fixedCell := named.filter (fun v => cell v = c)
    let freeCell := univ.filter (fun v => cell v = c ∧ v ∉ named)
    have hApart : Disjoint fixedCell freeCell := disjoint_left.mpr
      (fun v hv hw => (mem_filter.mp hw).2.2 (mem_filter.mp hv).1)
    have hWhole : (univ.filter (fun v => cell v = c)) = fixedCell ∪ freeCell := by
      ext v
      by_cases hv : v ∈ named <;> simp [fixedCell,freeCell,hv]
    rw [hWhole,sum_union hApart]
    have hFixedSum : (∑ v ∈ fixedCell, decoded v j) = ∑ v ∈ fixedCell, fixed v j :=
      sum_congr rfl (fun v hv => congrFun (hKeep v (mem_filter.mp hv).1) j)
    rw [hFixedSum]
    exact (congrArg (fun z => (∑ v ∈ fixedCell, fixed v j) + z) (hSum c (fun r => r j))).trans (hCol c j)

#print axioms record_decode_integer_rows

end DLP.PaperC
