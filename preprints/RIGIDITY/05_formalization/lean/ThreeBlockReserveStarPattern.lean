import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Unordered edge coordinates in a query for one candidate vertex. -/
noncomputable def reserveStarPattern {V : Type*} (roots : Finset V) (candidate : V) :
    Finset (Sym2 V) := roots.image (fun r => s(r,candidate))

/-- All queries through distinct candidates in a target cell use
disjoint edge variables, provided none of the roots is in that cell. -/
theorem reserve_star_patterns_disjoint {V : Type*} {roots pool : Finset V}
    (hSep : Disjoint roots pool) {a b : V} (ha : a ∈ pool) (hb : b ∈ pool) (hne : a ≠ b) :
    Disjoint (reserveStarPattern roots a) (reserveStarPattern roots b) := by
  apply disjoint_left.mpr
  intro e ea eb
  obtain ⟨r,hr,he⟩ := mem_image.mp ea
  obtain ⟨s,hs,hf⟩ := mem_image.mp eb
  rcases Sym2.eq_iff.mp (he.trans hf.symm) with ⟨_,h⟩ | ⟨h,_⟩
  · exact hne h
  · exact (disjoint_left.mp hSep hr) (h.symm ▸ hb)

/-- The star event has one factor per root. -/
theorem reserve_star_pattern_product {V M : Type*} [CommMonoid M]
    (roots : Finset V) (candidate : V) (weight : Sym2 V → M) :
    (∏ e ∈ reserveStarPattern roots candidate, weight e) =
      ∏ r ∈ roots, weight s(r,candidate) := by
  unfold reserveStarPattern
  refine prod_image (g := fun r => s(r,candidate)) ?_
  intro r _ s _ he
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨hr,hs⟩
  · exact h
  · exact hr.trans hs

#print axioms reserve_star_patterns_disjoint
#print axioms reserve_star_pattern_product

end DLP.PaperC
