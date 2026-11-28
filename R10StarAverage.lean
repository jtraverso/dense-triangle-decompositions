module

public import R10StarMass

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Reindex the incident physical edges by the neighbors of their common
endpoint. -/
theorem incident_sum_neighbors (C : Complex V) (u : V) (p : UnorderedEdge C → ℝ) :
    (∑ e, incidentEdgeIndicator C u e*p e) =
      ∑ v ∈ C.nbrs u, physicalPotential C p u v := by
  let E := (univ : Finset (UnorderedEdge C)).filter (u ∈ ·.val)
  have hfilter : (∑ e, incidentEdgeIndicator C u e*p e) = ∑ e ∈ E, p e := by
    simp only [E, sum_filter, incidentEdgeIndicator, ite_mul, one_mul, zero_mul]
  rw [hfilter]
  let edge (v : ↥(C.nbrs u)) : UnorderedEdge C :=
    ⟨s(u,v.val),mem_edgeFinset.mpr (C.mem_nbrs.mp v.property)⟩
  rw [← sum_attach (C.nbrs u) (physicalPotential C p u)]
  symm
  apply sum_bij (fun v _ => edge v)
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _,by simp [edge]⟩
  · intro v _ w _ h
    apply Subtype.ext
    have hval : s(u,v.val) = s(u,w.val) := congrArg Subtype.val h
    simpa [(C.mem_nbrs.mp w.property).ne] using hval
  · intro e he
    have hu : u ∈ e.val := (mem_filter.mp he).2
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp hj
      rcases Sym2.mem_iff.mp hu with h | h
      · subst a
        exact ⟨⟨b,C.mem_nbrs.mpr hab⟩,mem_attach _ _,rfl⟩
      · subst b
        exact ⟨⟨a,C.mem_nbrs.mpr hab.symm⟩,mem_attach _ _,Subtype.ext Sym2.eq_swap⟩
  · intro v _
    have h : C.graph.Adj u v.val := C.mem_nbrs.mp v.property
    simp only [physicalPotential,dite_eq_left h,edge]

theorem incident_indicator_sum (C : Complex V) (u : V) :
    (∑ e, incidentEdgeIndicator C u e) = C.degree u := by
  have h := incident_sum_neighbors C u (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold Complex.degree
  calc
    _ = ∑ _ ∈ C.nbrs u, (1 : ℝ) := by
      apply sum_congr rfl
      intro v hv
      simp only [physicalPotential,dite_eq_left (C.mem_nbrs.mp hv)]
    _ = _ := by simp

/-- Across all vertex stars each physical edge contributes twice. -/
theorem sum_incident_potential_budget (C : Complex V) (p : UnorderedEdge C → ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u, |physicalPotential C p u v|) = 2*∑ e, |p e| := by
  have hs (u : V) : (∑ v ∈ C.nbrs u, |physicalPotential C p u v|) =
      ∑ e, incidentEdgeIndicator C u e*|p e| := by
    rw [incident_sum_neighbors C u (fun e => |p e|)]
    apply sum_congr rfl
    intro v hv
    simp only [physicalPotential,dite_eq_left (C.mem_nbrs.mp hv)]
  have hind (e : UnorderedEdge C) : ∑ u, incidentEdgeIndicator C u e = 2 := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have h : a ≠ b := (mem_edgeFinset.mp hj).ne
      have hset : (univ.filter fun u : V => u ∈ s(a,b)) = {a,b} := by
        ext u
        simp [Sym2.mem_iff]
      change (∑ u : V, if u ∈ s(a,b) then (1 : ℝ) else 0) = 2
      rw [← sum_filter, hset]
      simp [h]
  simp only [hs]
  rw [sum_comm]
  simp only [← sum_mul,hind,mul_sum]

end
end DLP.R10

#print axioms DLP.R10.incident_sum_neighbors
#print axioms DLP.R10.incident_indicator_sum
#print axioms DLP.R10.sum_incident_potential_budget
