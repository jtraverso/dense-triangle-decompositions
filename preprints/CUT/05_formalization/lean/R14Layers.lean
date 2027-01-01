module

public import R14HardSlices

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Robust adjacency in the original host, allowing either orientation. -/
def RobustPair (C : Complex V) (T U : Finset V) : Prop :=
  ∃ a b c y z : V, T = {a,b,c} ∧ U = {a,y,z} ∧ [a,b,c,y,z].Nodup ∧
    C.order/10000 ≤ (pairWitnesses C a b c y z).card

def robustPartners (C : Complex V) (T : Finset V) : Finset (Finset V) :=
  (C.graph.cliqueFinset 3).filter (RobustPair C T)

theorem robustPair_symm (C : Complex V) {T U : Finset V} :
    RobustPair C T U → RobustPair C U T := by
  rintro ⟨a,b,c,y,z,rfl,rfl,hd,hw⟩
  have h' : ([b,c] ++ [y,z]).Perm ([y,z] ++ [b,c]) := List.perm_append_comm
  have h : [a,b,c,y,z].Perm [a,y,z,b,c] := h'.cons a
  exact ⟨a,y,z,b,c,rfl,rfl,h.nodup_iff.mp hd,
    (pairWitnesses_swap_roots C a b c y z) ▸ hw⟩

def absorbableLayer (C : Complex V) : ℕ → Finset (Finset V)
  | 0 => C.faces
  | j+1 =>
    let E := absorbableLayer C j
    E ∪ (C.graph.cliqueFinset 3).filter (fun T =>
      C.order^2/100000 ≤ ((robustPartners C T ∩ E).card : ℝ))

theorem absorbableLayer_step (C : Complex V) (j : ℕ) :
    absorbableLayer C j ⊆ absorbableLayer C (j+1) :=
  subset_union_left

theorem absorbableLayer_subset_cliques (C : Complex V) (j : ℕ) :
    absorbableLayer C j ⊆ C.graph.cliqueFinset 3 := by
  induction j with
  | zero => exact fun T hT => mem_cliqueFinset_iff.mpr (C.face_valid T hT)
  | succ j ih => exact union_subset ih (filter_subset _ _)

theorem robust_partner_row_mem (C : Complex V)
    (hn : 0 < C.order) {a b c y z : V}
    (hT : C.graph.IsNClique 3 ({a,b,c} : Finset V))
    (hy : y ∉ ({a,b,c} : Finset V)) (hz : z ∈ robustPartnerRow C a b c y) :
    ({a,y,z} : Finset V) ∈ robustPartners C {a,b,c} := by
  obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp hT
  have hzr := (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hy' : y ≠ a ∧ y ≠ b ∧ y ≠ c := by simpa using hy
  have hz' : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ y := by simpa using hzr
  have hw := (mem_filter.mp hz).2
  have hc : 0 < (pairWitnesses C a b c y z).card := by
    have hh : 0 < C.order/10000 := by positivity
    exact_mod_cast hh.trans_le hw
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨_,_,habz,hayc,_,hxyz⟩ := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
    ⟨(C.tri_adj hayc).1,(C.tri_adj habz).2.1,(C.tri_adj hxyz).2.2⟩),?_⟩
  refine ⟨a,b,c,y,z,rfl,rfl,?_,hw⟩
  obtain ⟨hya,hyb,hyc⟩ := hy'
  obtain ⟨hza,hzb,hzc,hzy⟩ := hz'
  simp [List.nodup_cons,hab.ne,hac.ne,hbc.ne,hya.symm,hyb.symm,hyc.symm,
    hza.symm,hzb.symm,hzc.symm,hzy.symm]

/-- A hard triangle has many first partner vertices with many partners
still outside the preceding absorbable layer. -/
theorem hard_layer_partner_supply (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (j : ℕ) {a b c : V}
    (hT : C.graph.IsNClique 3 ({a,b,c} : Finset V))
    (hhard : ({a,b,c} : Finset V) ∉ absorbableLayer C (j+1)) :
    ∃ Y : Finset V, Y ⊆ C.link a c \ {a,b,c} ∧ (27/50 : ℝ)*C.order ≤ Y.card ∧
      ∀ y ∈ Y,
        (((robustPartnerRow C a b c y).filter
          (fun z => ({a,y,z} : Finset V) ∈ absorbableLayer C j)).card : ℝ) ≤ C.order/200 ∧
        (3/25 : ℝ)*C.order ≤
          (((robustPartnerRow C a b c y).filter
            (fun z => ({a,y,z} : Finset V) ∉ absorbableLayer C j)).card : ℝ) := by
  let T : Finset V := {a,b,c}
  let U := robustPartners C T ∩ absorbableLayer C j
  have hU : (U.card : ℝ) ≤ C.order^2/100000 := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hc
    exact hhard (mem_union_right _ (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hT,hc⟩))
  obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp hT
  obtain ⟨Y,hY,hsize,hrows⟩ := hard_layer_slices C hd h₂ hreg hn hab hac hbc U hU
  refine ⟨Y,hY,hsize,fun y hy => ?_⟩
  have hyT : y ∉ ({a,b,c} : Finset V) := (mem_sdiff.mp (hY hy)).2
  have heq (z : V) (hz : z ∈ robustPartnerRow C a b c y) :
      ({a,y,z} : Finset V) ∈ U ↔ ({a,y,z} : Finset V) ∈ absorbableLayer C j := by
    have hp : ({a,y,z} : Finset V) ∈ robustPartners C T :=
      robust_partner_row_mem C (by linarith : 0 < C.order) hT hyT hz
    exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨hp,h⟩⟩
  have hgood : ((robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∈ U)) =
      (robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∈ absorbableLayer C j) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right (heq z)
  have hbad : ((robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∉ U)) =
      (robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∉ absorbableLayer C j) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right (fun hz => not_congr (heq z hz))
  simpa only [hgood,hbad] using hrows y hy

end
end DLP.Round14

#print axioms DLP.Round14.absorbableLayer_step
#print axioms DLP.Round14.absorbableLayer_subset_cliques
#print axioms DLP.Round14.robustPair_symm
#print axioms DLP.Round14.robust_partner_row_mem
#print axioms DLP.Round14.hard_layer_partner_supply
