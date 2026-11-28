module

public import R10StarReference
public import R10StarOpposite
public import R10StarAverage

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem opposite_eq_on_triangle (C : Complex V) (u : V) (t : ↥(faceStar C u))
    {a b : V} (ht : C.Tri u a b) (hf : t.val.val = {u,a,b}) :
    (starOpposite C u t).val = s(a,b) := by
  have he := starOpposite_spec C u t
  rw [hf] at he
  have ha : a ∈ (starOpposite C u t).val := by
    apply Sym2.mem_toFinset.mp
    have hh : a ∈ insert u (starOpposite C u t).val.toFinset := by rw [← he]; simp
    exact (mem_insert.mp hh).resolve_left (C.tri_adj ht).1.ne.symm
  have hb : b ∈ (starOpposite C u t).val := by
    apply Sym2.mem_toFinset.mp
    have hh : b ∈ insert u (starOpposite C u t).val.toFinset := by rw [← he]; simp
    exact (mem_insert.mp hh).resolve_left (C.tri_adj ht).2.1.ne.symm
  exact (Sym2.mem_and_mem_iff (C.tri_adj ht).2.2.ne).mp ⟨ha,hb⟩

private def starNeighborCharge (C : Complex V) (u : V) (s : V → ℝ)
    (e : UnorderedEdge C) : ℝ :=
  Sym2.lift ⟨fun a b => (if a = u then s b else 0)+(if b = u then s a else 0),
    fun _ _ => add_comm _ _⟩ e.val

private theorem starNeighborCharge_sum (C : Complex V) (u : V) (s : V → ℝ) :
    (∑ e, starNeighborCharge C u s e) = ∑ a ∈ C.nbrs u, s a := by
  have he (e : UnorderedEdge C) :
      incidentEdgeIndicator C u e*starNeighborCharge C u s e = starNeighborCharge C u s e := by
    rcases e with ⟨i,hi⟩
    induction i using Sym2.ind with
    | _ a b =>
      by_cases ha : a = u
      · subst a; simp [incidentEdgeIndicator,Sym2.mem_iff]
      · by_cases hb : b = u
        · subst b; simp [incidentEdgeIndicator,Sym2.mem_iff]
        · simp [incidentEdgeIndicator,starNeighborCharge,Sym2.mem_iff,ha,hb,Ne.symm ha,Ne.symm hb]
  calc
    _ = ∑ e, incidentEdgeIndicator C u e*starNeighborCharge C u s e :=
      sum_congr rfl (fun e _ => (he e).symm)
    _ = ∑ a ∈ C.nbrs u, physicalPotential C (starNeighborCharge C u s) u a :=
      incident_sum_neighbors C u _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have h := C.mem_nbrs.mp ha
      simp [physicalPotential,dite_eq_left h,starNeighborCharge,h.ne.symm]

private theorem starNeighborCharge_face (C : Complex V) (u : V) (s : V → ℝ)
    {a b : V} (ht : C.Tri u a b) :
    (∑ e, unorderedMatrix C e ⟨{u,a,b},ht⟩*starNeighborCharge C u s e) =
      s a+s b := by
  obtain ⟨hua,hub,hab⟩ := C.tri_adj ht
  rw [face_potential_sum C _ ht]
  simp [physicalPotential,dite_eq_left hua,dite_eq_left hub,dite_eq_left hab,
    starNeighborCharge,hua.ne.symm,hub.ne.symm]

private theorem star_neighbor_face_budget (C : Complex V) (u : V) (s : V → ℝ)
    (hs : ∀ v, 0 ≤ s v) :
    (∑ t ∈ (faceStar C u).attach,
      ∑ e, unorderedMatrix C e t.val*starNeighborCharge C u s e) ≤ C.order*∑ v, s v := by
  let z := starNeighborCharge C u s
  have hz (e : UnorderedEdge C) : 0 ≤ z e := by
    rcases e with ⟨i,hi⟩
    induction i using Sym2.ind with
    | _ a b =>
      change 0 ≤ (if a = u then s b else 0)+(if b = u then s a else 0)
      exact add_nonneg (by split <;> simp [hs]) (by split <;> simp [hs])
  have hA (e : UnorderedEdge C) (t : Face C) : 0 ≤ unorderedMatrix C e t := by
    unfold unorderedMatrix
    split <;> norm_num
  calc
    _ = ∑ t ∈ faceStar C u, ∑ e, unorderedMatrix C e t*z e :=
      sum_attach _ _
    _ ≤ ∑ t, ∑ e, unorderedMatrix C e t*z e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ =>
        sum_nonneg (fun e _ => mul_nonneg (hA e t) (hz e)))
    _ = ∑ e, (∑ t, unorderedMatrix C e t)*z e := by
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ ∑ e, C.order*z e := sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_right (unordered_row_sum C e) (hz e))
    _ = C.order*(∑ a ∈ C.nbrs u, s a) := by
      rw [← mul_sum, starNeighborCharge_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hs a))
      (C.order_pos u).le

/-- Negative log-reference mass at a physical star is paid from the
opposite edges and one vertex charge at each of the other two endpoints. -/
theorem star_reference_negative_log_budget (C : Complex V) (u : V) (s : V → ℝ)
    (p : UnorderedEdge C → ℝ) (m : Face C → ℝ)
    (hs : ∀ v, 0 ≤ s v) (hm : ∀ t, 0 < m t)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) :
    (∑ t ∈ (faceStar C u).attach, max 0 (-Real.log (starReference C u s p m t.val))) ≤
      (∑ e, |p e|)+8*C.order*(∑ v, s v) := by
  have ht (t : ↥(faceStar C u)) : max 0 (-Real.log (starReference C u s p m t.val)) ≤
      |p (starOpposite C u t)|+8*(∑ e,
        unorderedMatrix C e t.val*starNeighborCharge C u s e) := by
    obtain ⟨a,b,hT,hf⟩ := star_face_vertices C u t.val t.property
    have hval : t.val = (⟨{u,a,b},hT⟩ : Face C) := Subtype.ext hf
    have he : starOpposite C u t = ⟨s(a,b),mem_edgeFinset.mpr (C.tri_adj hT).2.2⟩ :=
      Subtype.ext (opposite_eq_on_triangle C u t hT hf)
    rw [hval,star_reference_log C u s p m hm hg hT,starNeighborCharge_face C u s hT]
    have hp : physicalPotential C p a b = p (starOpposite C u t) := by
      rw [he]
      simp only [physicalPotential,dite_eq_left (C.tri_adj hT).2.2]
    rw [hp]
    apply max_le
    · linarith only [abs_nonneg (p (starOpposite C u t)),hs a,hs b]
    · linarith only [neg_abs_le (p (starOpposite C u t))]
  calc
    _ ≤ ∑ t ∈ (faceStar C u).attach,
        (|p (starOpposite C u t)|+8*(∑ e,
          unorderedMatrix C e t.val*starNeighborCharge C u s e)) :=
      sum_le_sum (fun t _ => ht t)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      have h₁ := star_opposite_absolute_budget C u p
      have h₂ := star_neighbor_face_budget C u s hs
      nlinarith only [h₁,h₂]

end
end DLP.R10

#print axioms DLP.R10.star_reference_negative_log_budget
