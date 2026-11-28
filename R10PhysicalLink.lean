module

public import R10DenseLinkInversion
public import R10HostBudgets

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev StarNeighbor (C : Complex V) (u : V) := ↥(C.nbrs u)

/-- The graph of permitted faces through a fixed vertex. -/
def physicalLink (C : Complex V) (u : V) : SimpleGraph (StarNeighbor C u) where
  Adj a b := C.Tri u a.val b.val
  symm := ⟨fun a b hab => (C.tri_swap_right u a.val b.val).mp hab⟩
  loopless := ⟨fun _ h => (C.tri_ne h).2.2 rfl⟩

instance (C : Complex V) (u : V) : DecidableRel (physicalLink C u).Adj :=
  fun a b => inferInstanceAs (Decidable (C.Tri u a.val b.val))

/-- The neighbors of a vertex in the physical link are exactly the
permitted extensions of its incident host edge. -/
theorem physicalLink_neighborFinset_map (C : Complex V) (u : V) (a : StarNeighbor C u) :
    ((physicalLink C u).neighborFinset a).map ⟨Subtype.val,Subtype.val_injective⟩ =
      C.link u a.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact C.mem_link.mpr (((physicalLink C u).mem_neighborFinset a b).mp hb)
  · intro hv
    have ht := C.mem_link.mp hv
    let b : StarNeighbor C u := ⟨v,C.mem_nbrs.mpr (C.tri_adj ht).2.1⟩
    exact mem_map.mpr ⟨b,((physicalLink C u).mem_neighborFinset a b).mpr ht,rfl⟩

theorem physicalLink_card (C : Complex V) (u : V) (a : StarNeighbor C u) :
    ((physicalLink C u).neighborFinset a).card = (C.link u a.val).card := by
  rw [← physicalLink_neighborFinset_map C u a,card_map]

/-- R10 link inversion on the actual vertex links of an optimized DLP host. -/
theorem physical_link_inversion (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1)
    (u : V) (label : StarNeighbor C u → ℝ) :
    (∑ a, |label a|) ≤ (30/C.order) *
      ∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b| := by
  apply dense_link_inversion (physicalLink C u) label (C.order_pos u)
  · have h : Fintype.card (StarNeighbor C u) ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change ((Fintype.card (StarNeighbor C u) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast h
  · intro a
    rw [physicalLink_card]
    have huv := C.mem_nbrs.mp a.property
    let e : Edge C := ⟨(u,a.val),huv⟩
    have hrow := unordered_row_sum_lower C hC h₂ hregion
      ⟨s(u,a.val),mem_edgeFinset.mpr huv⟩
    have hload := unordered_load C (fun _ => 1) e
    rw [Incidence.load_const, degree_eq_link_card] at hload
    simp only [mul_one] at hload
    change (∑ t, unorderedMatrix C ⟨s(u,a.val),mem_edgeFinset.mpr huv⟩ t) =
      ((C.link u a.val).card : ℝ) at hload
    exact hrow.trans_eq hload

end
end DLP.R10

#print axioms DLP.R10.physicalLink_neighborFinset_map
#print axioms DLP.R10.physicalLink_card
#print axioms DLP.R10.physical_link_inversion
