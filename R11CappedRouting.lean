module

public import R11RouteDegreeLedger

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

noncomputable section
open Classical

variable {V I : Type*} [Fintype V]

def FourEdgeRoute.aux (p : FourEdgeRoute V) : Finset V := {p.x,p.y,p.z}

private theorem FourEdgeRoute.aux_card (p : FourEdgeRoute V) : p.aux.card ≤ 3 := by
  exact (card_insert_le _ _).trans (by
    have := card_insert_le p.y ({p.z} : Finset V)
    simp only [card_singleton] at this
    omega)

private theorem FourEdgeRoute.auxUses_le_one (p : FourEdgeRoute V)
    (h : [p.u,p.x,p.y,p.z,p.v].Nodup) (w : V) : p.auxUses w ≤ 1 := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h
  unfold FourEdgeRoute.auxUses
  split_ifs <;> simp_all

private theorem FourEdgeRoute.auxUses_zero (p : FourEdgeRoute V) (w : V) (h : w ∉ p.aux) :
    p.auxUses w = 0 := by
  simp only [FourEdgeRoute.aux,mem_insert,mem_singleton,not_or] at h
  simp [FourEdgeRoute.auxUses,h.1,h.2.1,h.2.2]

set_option maxHeartbeats 2400000 in
/-- Route a catalogue of edges with bounded auxiliary usage, disjoint
physical edges and disjoint auxiliaries within specified conflicts.
Only the fixed forbidden vertices and the conflicting earlier paths
enter the exclusions beyond the common cap and used graph. -/
theorem capped_four_edge_routes (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (D : SimpleGraph V) [DecidableRel D.Adj] (s : Finset I) (u v : I → V)
    (avoid : I → Finset V) (conflict : I → Finset I)
    (hsymm : ∀ i j, j ∈ conflict i → i ∈ conflict j)
    (d R K B L J : ℕ) (hK : 0 < K) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hroots : ∀ w, (∑ i ∈ s, ((if w = u i then 1 else 0) + (if w = v i then 1 else 0))) ≤ R)
    (hends : ∀ i ∈ s, u i ≠ v i) (havoid : ∀ i ∈ s, (avoid i).card ≤ L)
    (hconf : ∀ i ∈ s, (conflict i).card ≤ J) (hcap : 3*s.card ≤ K*B)
    (hspace : (B : ℝ)+L+3*J+2*(d+R+2*K)+4 < (1-4*d₁)*C.order) :
    ∃ p : I → FourEdgeRoute V,
      (∀ i ∈ s, (p i).u = u i ∧ (p i).v = v i ∧ [(p i).u,(p i).x,(p i).y,(p i).z,(p i).v].Nodup ∧
        (p i).edges ⊆ C.graph.edgeFinset ∧ Disjoint (p i).edges D.edgeFinset ∧ Disjoint (p i).aux (avoid i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i).edges (p j).edges) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ conflict i → Disjoint (p i).aux (p j).aux) ∧
      (∀ w, (∑ i ∈ s, (p i).auxUses w) ≤ K) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => ⟨u i,u i,u i,u i,v i⟩,by simp,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    have hroot' w : (∑ j ∈ s, ((if w = u j then 1 else 0) + (if w = v j then 1 else 0))) ≤ R :=
      (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => Nat.zero_le _)).trans (hroots w)
    have hcap' : 3*s.card ≤ K*B := by
      rw [card_insert_of_notMem hi] at hcap
      omega
    obtain ⟨p,hvalid,hdis,hconflict,hquota⟩ := ih hroot'
      (fun j hj => hends j (mem_insert_of_mem hj)) (fun j hj => havoid j (mem_insert_of_mem hj))
      (fun j hj => hconf j (mem_insert_of_mem hj)) hcap'
    let capped := (univ : Finset V).filter (fun w => K ≤ ∑ j ∈ s, (p j).auxUses w)
    have hcount : capped.card ≤ B :=
      Nat.le_of_mul_le_mul_left ((route_auxiliary_cap s p K).trans hcap') hK
    let near := (s ∩ conflict i).biUnion (fun j => (p j).aux)
    have hnear : near.card ≤ 3*J := by
      have hc := card_biUnion_le_card_mul (s ∩ conflict i) (fun j => (p j).aux) 3
        (fun j _ => (p j).aux_card)
      exact hc.trans (by calc
        _ ≤ J*3 := Nat.mul_le_mul_right 3 ((card_le_card inter_subset_right).trans (hconf i (mem_insert_self _ _)))
        _ = _ := Nat.mul_comm _ _)
    let S := capped ∪ avoid i ∪ near
    have hS : S.card ≤ B+L+3*J := by
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hcount (havoid i (mem_insert_self _ _)))) hnear)
    let used := Round14.protectEdges D (s.biUnion (fun j => (p j).edges))
    have hused w : (used.neighborFinset w).card ≤ d+R+2*K := by
      have he : (∑ j ∈ s, (p j).rootUses w) = ∑ j ∈ s, ((if w = u j then 1 else 0) + (if w = v j then 1 else 0)) :=
        sum_congr rfl (fun j hj => by simp [(hvalid j hj).1,(hvalid j hj).2.1,FourEdgeRoute.rootUses])
      exact (protected_routes_degree D s p w).trans (Nat.add_le_add (Nat.add_le_add (hD w)
        (he.symm ▸ hroot' w)) (Nat.mul_le_mul_left _ (hquota w)))
    have hSr : (S.card : ℝ) ≤ B+L+3*J := by exact_mod_cast hS
    obtain ⟨a,b,c,ha,hb,hc,hn,hu₁,hu₂,hu₃,hu₄,hd₁,hd₂,hd₃,hd₄⟩ :=
      fresh_four_edge_path C hdegree used S (d+R+2*K) hused (by push_cast; linarith) (u i) (v i)
        (hends i (mem_insert_self _ _))
    let new : FourEdgeRoute V := ⟨u i,a,b,c,v i⟩
    have hnew : Disjoint new.aux S := by
      apply Finset.disjoint_left.mpr
      intro z hz
      simp only [new,FourEdgeRoute.aux,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hsep : Disjoint new.edges used.edgeFinset := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      simp only [new,FourEdgeRoute.edges,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hd₁ (mem_edgeFinset.mp hf)
      · exact hd₂ (mem_edgeFinset.mp hf)
      · exact hd₃ (mem_edgeFinset.mp hf)
      · exact hd₄ (mem_edgeFinset.mp hf)
    have hloops : ∀ e ∈ s.biUnion (fun j => (p j).edges), ¬e.IsDiag := by
      intro e he
      obtain ⟨j,hj,he'⟩ := mem_biUnion.mp he
      exact C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp ((hvalid j hj).2.2.2.1 he'))
    obtain ⟨hDsep,hPsep⟩ := Round14.protectEdges_disjoint D _ new.edges hloops hsep
    let q := Function.update p i new
    have hq j (hj : j ∈ s) : q j = p j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hqi : q i = new := Function.update_self _ _ _
    refine ⟨q,?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hqi]
        refine ⟨rfl,rfl,hn,?_,hDsep,hnew.mono_right (subset_union_right.trans subset_union_left)⟩
        intro e he
        simp only [new,FourEdgeRoute.edges,mem_insert,mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFinset.mpr (by assumption)
      · rw [hq j hj]
        exact hvalid j hj
    · intro j hj l hl hjl
      have hadd z (hz : z ∈ s) : Disjoint new.edges (p z).edges :=
        hPsep.mono_right (fun e he => mem_biUnion.mpr ⟨z,hz,he⟩)
      by_cases hji : j = i
      · subst j
        have hlS := (mem_insert.mp hl).resolve_left hjl.symm
        rw [hqi,hq l hlS]
        exact hadd _ hlS
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          rw [hqi,hq j hjS]
          exact (hadd _ hjS).symm
        · have hlS := (mem_insert.mp hl).resolve_left hli
          rw [hq j hjS,hq l hlS]
          exact hdis _ hjS _ hlS hjl
    · intro j hj l hl hne hrel
      have hadd z (hz : z ∈ s) (hr : z ∈ conflict i) : Disjoint new.aux (p z).aux :=
        hnew.mono_right (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨hz,hr⟩,he⟩))
      by_cases hji : j = i
      · subst j
        have hlS := (mem_insert.mp hl).resolve_left hne.symm
        rw [hqi,hq l hlS]
        exact hadd _ hlS hrel
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          rw [hqi,hq j hjS]
          exact (hadd _ hjS (hsymm _ _ hrel)).symm
        · have hlS := (mem_insert.mp hl).resolve_left hli
          rw [hq j hjS,hq l hlS]
          exact hconflict _ hjS _ hlS hne hrel
    · intro w
      rw [sum_insert hi,hqi,sum_congr rfl (fun j hj => by rw [hq j hj])]
      by_cases hc : w ∈ capped
      · have hnot : w ∉ new.aux := fun hw => Finset.disjoint_left.mp hnew hw
          (mem_union_left _ (mem_union_left _ hc))
        rw [new.auxUses_zero w hnot,zero_add]
        exact hquota w
      · have hlt : (∑ j ∈ s, (p j).auxUses w) < K := by simpa [capped,not_le] using hc
        have hn' := new.auxUses_le_one hn w
        omega

end
end DLP.Round11

#print axioms DLP.Round11.capped_four_edge_routes
