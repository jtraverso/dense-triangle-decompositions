module

public import R10PhysicalGibbs
public import R10PhysicalStarKL

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def incidentEdgeIndicator (C : Complex V) (u : V) (e : UnorderedEdge C) : ℝ :=
  if u ∈ e.val then 1 else 0

private theorem incidentEdgeIndicator_pair (C : Complex V) (u : V) {a b : V}
    (h : C.graph.Adj a b) :
    physicalPotential C (incidentEdgeIndicator C u) a b =
      if u = a ∨ u = b then 1 else 0 := by
  simp only [physicalPotential,dite_eq_left h,incidentEdgeIndicator,Sym2.mem_iff]

/-- Each face of the star uses two of the incident edges, and every other
face uses zero. -/
theorem incident_face_sum (C : Complex V) (u : V) (t : Face C) :
    (∑ e, unorderedMatrix C e t*incidentEdgeIndicator C u e) =
      if u ∈ t.val then 2 else 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ :=
    is3Clique_iff.mp (C.face_valid t.val t.property)
  have ht : C.Tri a b c := by
    change ({a,b,c} : Finset V) ∈ C.faces
    rw [← hT]
    exact t.property
  have he : t = ⟨{a,b,c},ht⟩ := Subtype.ext hT
  rw [he,face_potential_sum C _ ht,incidentEdgeIndicator_pair C u hab,
    incidentEdgeIndicator_pair C u hac,incidentEdgeIndicator_pair C u hbc]
  by_cases ha : u = a
  · subst u
    norm_num [hab.ne,hac.ne]
  by_cases hb : u = b
  · subst u
    norm_num [ha,hbc.ne]
  by_cases hc : u = c
  · subst u
    norm_num [ha,hb]
  · norm_num [ha,hb,hc]

/-- Double count face mass via the physical edges of the star. -/
theorem star_mass_pairing (C : Complex V) (u : V) (w : Face C → ℝ) :
    (∑ e, incidentEdgeIndicator C u e*(∑ t, unorderedMatrix C e t*w t)) =
      2 * ∑ t ∈ faceStar C u, w t := by
  rw [incidence_pairing (unorderedMatrix C) w (incidentEdgeIndicator C u)]
  simp only [incident_face_sum,faceStar,sum_filter,mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hu : u ∈ t.val <;> simp [hu,mul_comm]

/-- For exact normalized loads the mass in a physical vertex star depends
only on the host degree. -/
theorem normalized_star_mass (C : Complex V) (u : V) (w : Face C → ℝ)
    (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = C.order) :
    (∑ t ∈ faceStar C u, w t) =
      (∑ e, incidentEdgeIndicator C u e)*C.order/2 := by
  have h := star_mass_pairing C u w
  simp only [hw,← sum_mul] at h
  linarith

/-- The cardinality of a star is bounded by its normalized mass budget. -/
theorem star_card_le_normalized_budget (C : Complex V) (u : V) :
    ((faceStar C u).card : ℝ) ≤
      (∑ e, incidentEdgeIndicator C u e)*C.order/2 := by
  have h := star_mass_pairing C u (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  have hbound : (∑ e, incidentEdgeIndicator C u e*(∑ t, unorderedMatrix C e t)) ≤
      (∑ e, incidentEdgeIndicator C u e)*C.order := by
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    have hpos : 0 ≤ incidentEdgeIndicator C u e := by
      unfold incidentEdgeIndicator
      split <;> norm_num
    exact mul_le_mul_of_nonneg_left (unordered_row_sum C e) hpos
  linarith

end
end DLP.R10

#print axioms DLP.R10.incident_face_sum
#print axioms DLP.R10.star_mass_pairing
#print axioms DLP.R10.normalized_star_mass
#print axioms DLP.R10.star_card_le_normalized_budget
