module

public import R14ProtectedGraph

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

noncomputable section
open Classical

variable {V I : Type*} [Fintype V]

set_option maxHeartbeats 1900000 in
/-- A bounded private piece contributes to the degree of a vertex
only when it appears as a root or an allocated auxiliary. -/
theorem protected_absorber_degree (D : SimpleGraph V) [DecidableRel D.Adj] (s : Finset I)
    (A : I → Finset (Sym2 V)) (root aux : I → Finset V) (c : ℕ) (w : V)
    (hc : ∀ i ∈ s, (A i).card ≤ c)
    (hsupport : ∀ i ∈ s, ∀ e ∈ A i, ∀ v ∈ e, v ∈ root i ∪ aux i) :
    ((Round14.protectEdges D (s.biUnion A)).neighborFinset w).card ≤
      (D.neighborFinset w).card+c*((s.filter (fun i => w ∈ root i)).card+(s.filter (fun i => w ∈ aux i)).card) := by
  let N (i : I) := (SimpleGraph.fromEdgeSet (A i : Set (Sym2 V))).neighborFinset w
  have hsub : (Round14.protectEdges D (s.biUnion A)).neighborFinset w ⊆
      D.neighborFinset w ∪ s.biUnion N := by
    intro z hz
    simp only [mem_neighborFinset] at hz
    change D.Adj w z ∨ _ at hz
    rcases hz with hd | ha
    · exact mem_union_left _ (by simpa only [mem_neighborFinset] using hd)
    · obtain ⟨i,hi,he⟩ := mem_biUnion.mp (show s(w,z) ∈ s.biUnion A from ha.1)
      have hzN : z ∈ N i := by
        simp only [N,mem_neighborFinset,fromEdgeSet_adj]
        exact ⟨he,ha.2⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hzN⟩)
  have hpiece (i : I) (hi : i ∈ s) : (N i).card ≤
      (if w ∈ root i then c else 0)+(if w ∈ aux i then c else 0) := by
    let G := SimpleGraph.fromEdgeSet (A i : Set (Sym2 V))
    have hg : G.edgeFinset ⊆ A i := by
      intro e he
      have he' := mem_edgeFinset.mp he
      change e ∈ (SimpleGraph.fromEdgeSet (A i : Set (Sym2 V))).edgeSet at he'
      rw [edgeSet_fromEdgeSet,Set.mem_sdiff] at he'
      exact he'.1
    have hN : (N i).card ≤ c := (G.degree_le_card_edgeFinset w).trans ((card_le_card hg).trans (hc i hi))
    by_cases hr : w ∈ root i <;> by_cases ha : w ∈ aux i
    · simp only [ite_eq_left hr,ite_eq_left ha]; omega
    · simpa only [ite_eq_left hr,ite_eq_right ha,add_zero] using hN
    · simpa only [ite_eq_right hr,ite_eq_left ha,zero_add] using hN
    · have hn : N i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hz' : s(w,z) ∈ A i ∧ w ≠ z := by
          simpa only [N, mem_neighborFinset, fromEdgeSet_adj, Finset.mem_coe] using hz
        have he : s(w,z) ∈ A i := hz'.1
        exact (mem_union.mp (hsupport i hi _ he _ (by simp))).elim hr ha
      simp [hn,hr,ha]
  have hsum (S : I → Finset V) : (∑ i ∈ s, if w ∈ S i then c else 0) = c*(s.filter (fun i => w ∈ S i)).card :=
    (sum_filter (s := s) (fun i => w ∈ S i) (fun _ => c)).symm.trans (by simp [mul_comm])
  calc
    _ ≤ (D.neighborFinset w ∪ s.biUnion N).card := card_le_card hsub
    _ ≤ (D.neighborFinset w).card + (s.biUnion N).card := card_union_le _ _
    _ ≤ (D.neighborFinset w).card + ∑ i ∈ s, (N i).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ (D.neighborFinset w).card + ∑ i ∈ s, ((if w ∈ root i then c else 0)+(if w ∈ aux i then c else 0)) :=
      Nat.add_le_add_left (sum_le_sum fun i hi => hpiece i hi) _
    _ = _ := by rw [sum_add_distrib,hsum root,hsum aux,Nat.mul_add]

/-- A bound on the number of new vertices per piece bounds the
number of vertices at the auxiliary-use cap. -/
theorem absorber_auxiliary_cap (s : Finset I) (aux : I → Finset V) (K c : ℕ)
    (hc : ∀ i ∈ s, (aux i).card ≤ c) :
    K*((univ : Finset V).filter (fun v => K ≤ (s.filter (fun i => v ∈ aux i)).card)).card ≤ c*s.card := by
  let A := (univ : Finset V).filter (fun v => K ≤ (s.filter (fun i => v ∈ aux i)).card)
  have hrow (v : V) : (s.filter (fun i => v ∈ aux i)).card =
      ∑ i ∈ s, if v ∈ aux i then 1 else 0 := by
    rw [← sum_filter]; simp
  have hcol (i : I) : (∑ v : V, if v ∈ aux i then 1 else 0) = (aux i).card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
  calc
    _ = ∑ _ ∈ A, K := by simp [A,mul_comm]
    _ ≤ ∑ v ∈ A, (s.filter (fun i => v ∈ aux i)).card :=
      sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v : V, (s.filter (fun i => v ∈ aux i)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i ∈ s, (aux i).card := by simp_rw [hrow]; rw [sum_comm]; simp_rw [hcol]
    _ ≤ ∑ _ ∈ s, c := sum_le_sum hc
    _ = _ := by simp [mul_comm]

/-- Assign each root occurrence at `w` to one of its incident edges.
The catalogue's edge refinement then bounds its vertex root roles. -/
theorem catalogue_vertex_root_bound (s : Finset I) (E : Finset (Sym2 V))
    (root : I → Finset V) (P : I → Finset (Sym2 V)) (M : ℕ) (w : V)
    (hP : ∀ i ∈ s, P i ⊆ E)
    (hroot : ∀ i ∈ s, w ∈ root i → ∃ e ∈ P i, w ∈ e)
    (hM : ∀ e ∈ E, (s.filter (fun i => e ∈ P i)).card ≤ M) :
    (s.filter (fun i => w ∈ root i)).card ≤ (E.filter (fun e => w ∈ e)).card*M := by
  let F := E.filter (fun e => w ∈ e)
  let occurs (e : Sym2 V) := s.filter (fun i => e ∈ P i)
  have hsub : s.filter (fun i => w ∈ root i) ⊆ F.biUnion occurs := by
    intro i hi
    obtain ⟨his,hir⟩ := mem_filter.mp hi
    obtain ⟨e,he,hw⟩ := hroot i his hir
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨hP i his he,hw⟩,mem_filter.mpr ⟨his,he⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul F occurs M
    (fun e he => hM e (mem_filter.mp he).1))

end
end DLP.Round11

#print axioms DLP.Round11.protected_absorber_degree
#print axioms DLP.Round11.absorber_auxiliary_cap
#print axioms DLP.Round11.catalogue_vertex_root_bound
