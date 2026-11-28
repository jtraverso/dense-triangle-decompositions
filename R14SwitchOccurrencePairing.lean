module

public import R15SignedIncidence

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- One copy of each incidence of edge e, retaining the triangle
occurrence index even when the same triangle or edge occurs again. -/
abbrev EdgeOccurrence (w : Finset V → ℕ) (e : Sym2 V) :=
  Σ T : {T : Finset V // e ∈ triEdges T}, Fin (w T.val)

private theorem edgeOccurrence_card (w : Finset V → ℕ) (e : Sym2 V) :
    Fintype.card (EdgeOccurrence w e) = ∑ T ∈ univ.filter (fun T => e ∈ triEdges T), w T := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  symm
  exact Finset.sum_subtype (univ.filter (fun T => e ∈ triEdges T))
    (fun T => mem_filter_univ T) w

/-- A signed incidence relation pairs positive and negative occurrences
of each edge by a bijection. The per-edge choice is independent of the
other edges and retains all occurrence multiplicities. -/
theorem signed_edge_occurrence_pairing (r : Finset V → ℤ) (hr : signedTriangleIncidence r = 0) :
    ∀ e : Sym2 V,
      Nonempty (EdgeOccurrence (fun T => (r T).toNat) e ≃
        EdgeOccurrence (fun T => (-r T).toNat) e) := by
  intro e
  let F := univ.filter (fun T : Finset V => e ∈ triEdges T)
  have he := congrArg (fun f : Sym2 V → ℤ => f e) hr
  change (∑ T : Finset V, r T*ind (triEdges T) e) = 0 at he
  have hF : (∑ T ∈ F, r T) = 0 := by
    simpa only [F,ind,mul_ite,mul_one,mul_zero,← sum_filter] using he
  have hsplit (T : Finset V) : r T = ((r T).toNat : ℤ)-((-r T).toNat : ℤ) := by omega
  have hsum : (∑ T ∈ F, ((r T).toNat : ℤ)) = ∑ T ∈ F, ((-r T).toNat : ℤ) := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simpa only [← hsplit] using hF
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [edgeOccurrence_card,edgeOccurrence_card]
  exact_mod_cast hsum

end
end DLP.Round14

#print axioms DLP.Round14.signed_edge_occurrence_pairing
