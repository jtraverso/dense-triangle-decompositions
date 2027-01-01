module

public import R16ReserveDeletion
public import R10CountingEntropyTransfer

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The deletion incurred by the installed reserve loses at most
half the sum of its local neighbour losses. -/
theorem skeleton_edge_loss (C J : Complex V) (hG : J.graph ≤ C.graph)
    {dG : ℝ} (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG) :
    0 ≤ (C.graph.edgeFinset.card : ℝ)-(J.graph.edgeFinset.card : ℝ) ∧
      (C.graph.edgeFinset.card : ℝ)-(J.graph.edgeFinset.card : ℝ) ≤ C.order*dG/2 := by
  have hSub : J.graph.edgeFinset ⊆ C.graph.edgeFinset := fun e he =>
    mem_edgeFinset.mpr (edgeSet_mono hG (mem_edgeFinset.mp he))
  have hcards : ((C.graph.edgeFinset \ J.graph.edgeFinset).card : ℝ) =
      (C.graph.edgeFinset.card : ℝ)-(J.graph.edgeFinset.card : ℝ) := by
    have hc := card_sdiff_add_card_eq_card hSub
    exact eq_sub_of_add_eq (by exact_mod_cast hc)
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  let ι : UnorderedEdge C ↪ Sym2 V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : D.map ι = C.graph.edgeFinset \ J.graph.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact mem_sdiff.mpr ⟨f.property,(mem_filter.mp hf).2⟩
    · intro he
      obtain ⟨hc,hj⟩ := mem_sdiff.mp he
      exact mem_map.mpr ⟨⟨e,hc⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  rw [← hcards,← he,card_map]
  exact ⟨Nat.cast_nonneg _,deleted_edge_rows_bound C J hN⟩

/-- A fixed positive minimum-degree fraction gives the quadratic
mass bounds required in the stopping horizon. -/
theorem dense_host_quadratic_mass (J : Complex V) {d₁ d₂ : ℝ}
    (hJ : J.Dense d₁ d₂) (hd₁ : d₁ ≤ 1/2) :
    (1/12:ℝ)*J.order^2 ≤ (J.graph.edgeFinset.card : ℝ)/3 ∧
      (J.graph.edgeFinset.card : ℝ)/3 ≤ J.order^2 := by
  have hdeg (u : V) : J.order/2 ≤ (J.graph.degree u : ℝ) := by
    have h₀ : 0 ≤ J.order := by unfold Complex.order; positivity
    have hm := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-d₁ by linarith) h₀
    have h := (hJ.degree u)
    change (1-d₁)*J.order ≤ (J.nbrs u).card at h
    rw [← card_neighborFinset_eq_degree]
    have hNbr : J.graph.neighborFinset u = J.nbrs u := by
      ext v
      exact (mem_neighborFinset J.graph u v).trans J.mem_nbrs.symm
    rw [hNbr]
    convert hm.trans h using 1 <;> ring
  have hsum : (∑ u, (J.graph.degree u : ℝ)) = 2*(J.graph.edgeFinset.card : ℝ) := by
    exact_mod_cast J.graph.sum_degrees_eq_twice_card_edges
  have h := sum_le_sum (s := (univ : Finset V)) (fun u _ => hdeg u)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  change J.order*(J.order/2) ≤ ∑ u, (J.graph.degree u : ℝ) at h
  have hu := unordered_edge_count_le_order_sq J
  rw [Fintype.card_coe] at hu
  constructor
  · nlinarith only [h,hsum]
  · have h₀ : 0 ≤ (J.graph.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith only [hu,h₀]

end
end DLP.R10

#print axioms DLP.R10.skeleton_edge_loss
#print axioms DLP.R10.dense_host_quadratic_mass
