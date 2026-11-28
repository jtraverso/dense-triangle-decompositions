module

public import R10StarLogBudget

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private def orientedLinkFace (C : Complex V) (u : V) (a : StarNeighbor C u)
    (b : ↥((physicalLink C u).neighborFinset a)) : Face C :=
  ⟨{u,a.val,b.val.val}, ((physicalLink C u).mem_neighborFinset a b.val).mp b.property⟩

private theorem sum_oriented_link_faces (C : Complex V) (u : V) (w : Face C → ℝ) :
    (∑ a : StarNeighbor C u,
      ∑ b ∈ ((physicalLink C u).neighborFinset a).attach, w (orientedLinkFace C u a b)) =
      2*(∑ t ∈ faceStar C u, w t) := by
  have h := star_mass_pairing C u w
  rw [incident_sum_neighbors C u (fun e => ∑ t, unorderedMatrix C e t*w t)] at h
  calc
    _ = ∑ a ∈ (C.nbrs u).attach,
        physicalPotential C (fun e => ∑ t, unorderedMatrix C e t*w t) u a.val := by
      rw [attach_eq_univ]
      apply sum_congr rfl
      intro a _
      have ha := C.mem_nbrs.mp a.property
      rw [physicalPotential,dite_eq_left ha,sum_physical_link C u a.val ha w]
      let f (b : ↥((physicalLink C u).neighborFinset a)) : ↥(C.link u a.val) :=
        ⟨b.val.val,C.mem_link.mpr (((physicalLink C u).mem_neighborFinset a b.val).mp b.property)⟩
      apply sum_bij (fun b _ => f b)
      · intro b _
        exact mem_attach _ _
      · intro b _ c _ hbc
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : ↥(C.link u a.val) => v.val) hbc
      · intro v _
        have ht := C.mem_link.mp v.property
        let v' : StarNeighbor C u := ⟨v.val,C.mem_nbrs.mpr (C.tri_adj ht).2.1⟩
        let b : ↥((physicalLink C u).neighborFinset a) :=
          ⟨v', ((physicalLink C u).mem_neighborFinset a v').mpr ht⟩
        exact ⟨b,mem_attach _ _,Subtype.ext rfl⟩
      · intro b _
        rfl
    _ = _ := by rw [sum_attach (C.nbrs u)]; exact h

/-- Inversion of a physical link bounds the averaged incident potential
by the face-log mass of that star and the global opposite-edge budget. -/
theorem incident_average_le_log_budget (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    C.order*(∑ a ∈ C.nbrs u, |physicalPotential C p u a|) ≤
      60*((∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|)) := by
  let label (a : StarNeighbor C u) := physicalPotential C p u a.val
  let z (t : Face C) :=
    |Real.log (m t)|+ (if h : t ∈ faceStar C u then |p (starOpposite C u ⟨t,h⟩)| else 0)
  have hi := physical_link_inversion C hC h₂ hregion u label
  have hpair :
      (∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b|) ≤
        2*(∑ t ∈ faceStar C u, z t) := by
    rw [← sum_oriented_link_faces C u z]
    apply sum_le_sum
    intro a _
    rw [← sum_attach ((physicalLink C u).neighborFinset a) (fun b => |label a+label b|)]
    apply sum_le_sum
    intro b _
    have hT : C.Tri u a.val b.val.val :=
      ((physicalLink C u).mem_neighborFinset a b.val).mp b.property
    let t := orientedLinkFace C u a b
    have ht : t ∈ faceStar C u :=
      mem_filter.mpr ⟨mem_univ _,by simp [t,orientedLinkFace]⟩
    have ho : starOpposite C u ⟨t,ht⟩ =
        ⟨s(a.val,b.val.val),mem_edgeFinset.mpr (C.tri_adj hT).2.2⟩ :=
      Subtype.ext (opposite_eq_on_triangle C u ⟨t,ht⟩ hT rfl)
    have hlog := hg t
    change Real.log (m t) = ∑ e, unorderedMatrix C e ⟨{u,a.val,b.val.val},hT⟩*p e at hlog
    rw [face_potential_sum C p hT] at hlog
    have hlast : physicalPotential C p a.val b.val.val = p (starOpposite C u ⟨t,ht⟩) := by
      rw [ho]
      simp only [physicalPotential,dite_eq_left (C.tri_adj hT).2.2]
    change |label a+label b.val| ≤ z t
    dsimp only [z]
    rw [dite_eq_left ht]
    have he : label a+label b.val = Real.log (m t)-p (starOpposite C u ⟨t,ht⟩) := by
      dsimp only [label]
      rw [hlog,hlast]
      ring
    rw [he,sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le (Real.log (m t)) (-p (starOpposite C u ⟨t,ht⟩))
  have hz :
      (∑ t ∈ faceStar C u, z t) ≤ (∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|) := by
    rw [← sum_attach (faceStar C u) z]
    have h :
        (∑ t ∈ (faceStar C u).attach, z t.val) =
          (∑ t ∈ (faceStar C u).attach, |Real.log (m t.val)|)+
            (∑ t ∈ (faceStar C u).attach, |p (starOpposite C u t)|) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun t _ => by simp only [z,dite_eq_left t.property])
    rw [h,sum_attach (faceStar C u) (fun t => |Real.log (m t)|)]
    linarith only [star_opposite_absolute_budget C u p]
  have hleft : (∑ a : StarNeighbor C u, |label a|) =
      ∑ a ∈ C.nbrs u, |physicalPotential C p u a| := by
    simpa only [attach_eq_univ] using
      (sum_attach (C.nbrs u) (fun a => |physicalPotential C p u a|))
  have hu := C.order_pos u
  have hscale := mul_le_mul_of_nonneg_left hi hu.le
  have hcancel : C.order*(30/C.order) = 30 := by field_simp [hu.ne']
  rw [hleft,← mul_assoc,hcancel] at hscale
  linarith only [hscale,hpair,hz]

end
end DLP.R10

#print axioms DLP.R10.incident_average_le_log_budget
