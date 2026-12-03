import ThreeBlockReserveDistinguishedHost
import ThreeBlockReserveGroupTypical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

namespace ReserveGroupLedger

variable {V C L : Type} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}
variable (G : ReserveGroupLedger cell pairs L)

/-- A typical distinguished-label reserve supplies all geometric clone
pools required by the typed absorption theorem. -/
theorem reserved_clone_supply (A : G.Assignments) (pick : Sym2 C → Option L) (fallback : L)
    (F : Set (Multiset C)) (m n : ℕ) {η γ ζ : ℝ} (hζ : ζ ≤ γ^4/2)
    (hγ : 0 < γ ∧ γ ≤ 1)
    (hSize : ∀ z, η*n ≤ ((reserveCellVertices cell z).card : ℝ))
    (hScale : (m : ℝ)+5 ≤ (η*γ^4/2)*n)
    (hPick : ∀ z r, SupportsPair F z (cell r) →
      ∃ l, pick s(cell r,z) = some l ∧ G.CellQuery z {r} (fun _ => l) ∧
        γ ≤ G.baseOn (cell r) z l)
    (hTypical : ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
      |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
        ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
          ζ*(reserveCellVertices cell z).card) :
    ReserveCloneSupply (G.reservedHost A pick) F m := by
  apply reserveCloneSupply_of_raw_counts
  intro z S hS hBulk
  let kind (r : V) := (pick s(cell r,z)).getD fallback
  have hAt (r : V) (hr : r ∈ S) :
      pick s(cell r,z) = some (kind r) ∧
        G.CellQuery z {r} (fun _ => kind r) ∧ γ ≤ G.baseOn (cell r) z (kind r) := by
    obtain ⟨l,hl,hSingle,hD⟩ := hPick z r (hBulk r hr)
    simpa [kind,hl] using And.intro hl (And.intro hSingle hD)
  have hQuery : G.CellQuery z S kind := by
    intro r hr
    exact (hAt r hr).2.1 r (mem_singleton_self _)
  let P := reserveCellVertices cell z
  have hCount := hTypical z S kind (hS.trans (by decide)) hQuery
  have hProd : γ^4 ≤ ∏ r ∈ S, G.baseOn (cell r) z (kind r) := calc
    γ^4 ≤ γ^S.card := pow_le_pow_of_le_one hγ.1.le hγ.2 hS
    _ = ∏ _r ∈ S, γ := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hγ.1.le) (fun r hr => (hAt r hr).2.2)
  have hOne := mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg P.card)
  have hTwo := mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg P.card)
  have hThree := mul_le_mul_of_nonneg_right (hSize z) (show 0 ≤ γ^4/2 by positivity)
  have hLower :
      (m : ℝ)+5 ≤ ((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) := by
    nlinarith only [hOne,hTwo,hThree,(abs_le.mp hCount).1,hScale]
  have hSets :
      reserveClonePool (G.reservedHost A pick) z S ∅ =
        reserveQueryMatches cell (G.assembled A) z S kind := by
    ext v
    simp only [reserveClonePool,reserveQueryMatches,reserveCellVertices,mem_filter,mem_univ,true_and,
      notMem_empty,not_false_eq_true,and_true]
    constructor
    · rintro ⟨hv,h⟩
      exact ⟨hv,fun r hr =>
        (G.reserved_adj A pick (u := r) (v := v) (by change cell v = z at hv; rw [hv]; exact (hAt r hr).1)).mp
          (SimpleGraph.Adj.symm (h r hr))⟩
    · rintro ⟨hv,h⟩
      exact ⟨hv,fun r hr => SimpleGraph.Adj.symm
        ((G.reserved_adj A pick (u := r) (v := v)
          (by rw [hv]; exact (hAt r hr).1)).mpr (h r hr))⟩
  rw [hSets]
  exact_mod_cast hLower

end ReserveGroupLedger

#print axioms ReserveGroupLedger.reserved_clone_supply

end

end DLP.PaperC
