module

public import R15DenseFill

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- One matched edge occurrence receives a common two-edge and four-edge
subdivision. The three new vertices can be kept outside all original
roots and previous subdivisions by including them in S. -/
theorem fresh_switch_subdivision (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ)+4 < (1-4*d₁)*C.order)
    {u v : V} (huv : C.graph.Adj u v) :
    ∃ a b c, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ [u,v,a,b,c].Nodup ∧
      C.graph.IsNClique 3 ({u,v,a} : Finset V) ∧
      C.graph.IsNClique 3 ({u,a,b} : Finset V) ∧
      C.graph.IsNClique 3 ({v,a,c} : Finset V) := by
  let S₀ := insert u (insert v S)
  have h₀ : (S₀.card : ℝ) ≤ S.card+2 := by
    have h1 := card_insert_le u (insert v S)
    have h2 := card_insert_le v S
    exact_mod_cast (show S₀.card ≤ S.card+2 from h1.trans (by omega))
  obtain ⟨a,ha,hua,hva,_,_⟩ :=
    Round15.fresh_cone_apex C hdegree S₀ (by linarith) u v u v
  let S₁ := insert a S₀
  have h₁ : (S₁.card : ℝ) ≤ (S₀.card : ℝ)+1 := by exact_mod_cast card_insert_le a S₀
  obtain ⟨b,hb,hub,hab,_,_⟩ :=
    Round15.fresh_cone_apex C hdegree S₁ (by linarith) u a u a
  let S₂ := insert b S₁
  have h₂ : (S₂.card : ℝ) ≤ (S₁.card : ℝ)+1 := by exact_mod_cast card_insert_le b S₁
  obtain ⟨c,hc,hvc,hac,_,_⟩ :=
    Round15.fresh_cone_apex C hdegree S₂ (by linarith) v a v a
  simp only [S₂,S₁,S₀,mem_insert,not_or,ne_comm] at ha hb hc
  have huv₀ := huv.ne
  refine ⟨a,b,c,ha.2.2,hb.2.2.2,hc.2.2.2.2,?_,
    is3Clique_triple_iff.mpr ⟨huv,hua,hva⟩,is3Clique_triple_iff.mpr ⟨hua,hub,hab⟩,
    is3Clique_triple_iff.mpr ⟨hva,hvc,hac⟩⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    and_true,ne_comm] at huv₀ ⊢
  tauto

end
end DLP.Round14

#print axioms DLP.Round14.fresh_switch_subdivision
