module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import DLP.Trades

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle

/-- Four triangles on nine vertices share vertex zero. One tour
traverses all twelve edges in a single cycle with repeated visits to
zero. -/
def bouquetTour (i : Fin 12) : Fin 9 :=
  if i.val % 3 = 0 then 0 else ⟨2*(i.val/3)+i.val%3,by omega⟩

def bouquetTriangle (i : Fin 4) : Finset (Fin 9) :=
  {0,⟨2*i.val+1,by omega⟩,⟨2*i.val+2,by omega⟩}

def bouquetTriangleEdges (i : Fin 4) : Finset (Sym2 (Fin 9)) :=
  let x : Fin 9 := ⟨2*i.val+1,by omega⟩
  let y : Fin 9 := ⟨2*i.val+2,by omega⟩
  {s(0,x),s(0,y),s(x,y)}

theorem bouquet_triangle_edges (i : Fin 4) :
    triEdges (bouquetTriangle i) = bouquetTriangleEdges i := by
  let x : Fin 9 := ⟨2*i.val+1,by omega⟩
  let y : Fin 9 := ⟨2*i.val+2,by omega⟩
  have hx : (0 : Fin 9) ≠ x := fun h => by have hh := congrArg Fin.val h; change 0 = 2*i.val+1 at hh; omega
  have hy : (0 : Fin 9) ≠ y := fun h => by have hh := congrArg Fin.val h; change 0 = 2*i.val+2 at hh; omega
  have hxy : x ≠ y := fun h => by have hh := congrArg Fin.val h; change 2*i.val+1 = 2*i.val+2 at hh; omega
  ext e
  refine Sym2.inductionOn e (fun u v => ?_)
  simp only [bouquetTriangle,bouquetTriangleEdges,mem_triEdges,mem_insert,mem_singleton,
    Sym2.eq_iff]
  change ((u = 0 ∨ u = x ∨ u = y) ∧ (v = 0 ∨ v = x ∨ v = y) ∧ u ≠ v) ↔
    (u = 0 ∧ v = x ∨ u = x ∧ v = 0) ∨
      (u = 0 ∧ v = y ∨ u = y ∧ v = 0) ∨ (u = x ∧ v = y ∨ u = y ∧ v = x)
  aesop

theorem twelve_cycle_root_distinct : ∀ i : Fin 12, i ≠ finRotate 12 i := by decide

theorem twelve_cycle_edges_injective :
    Function.Injective (fun i : Fin 12 => s(i,finRotate 12 i)) := by
  change ∀ i j : Fin 12, s(i,finRotate 12 i) = s(j,finRotate 12 j) → i = j
  decide

theorem bouquet_root_distinct :
    ∀ i : Fin 12, bouquetTour i ≠ bouquetTour (finRotate 12 i) := by decide

theorem bouquet_edges_injective :
    Function.Injective (fun i : Fin 12 => s(bouquetTour i,bouquetTour (finRotate 12 i))) := by
  change ∀ i j : Fin 12,
    s(bouquetTour i,bouquetTour (finRotate 12 i)) =
      s(bouquetTour j,bouquetTour (finRotate 12 j)) → i = j
  decide

theorem bouquet_triangle_disjoint :
    ∀ i j : Fin 4, i ≠ j → Disjoint (triEdges (bouquetTriangle i)) (triEdges (bouquetTriangle j)) := by
  simp only [bouquet_triangle_edges]
  decide

theorem bouquet_triangle_cover :
    (univ : Finset (Fin 4)).biUnion (fun i => triEdges (bouquetTriangle i)) =
      (univ : Finset (Fin 12)).image (fun i => s(bouquetTour i,bouquetTour (finRotate 12 i))) := by
  simp only [bouquet_triangle_edges]
  decide

end DLP.Round11

#print axioms DLP.Round11.twelve_cycle_edges_injective
#print axioms DLP.Round11.bouquet_edges_injective
#print axioms DLP.Round11.bouquet_triangle_disjoint
#print axioms DLP.Round11.bouquet_triangle_cover
