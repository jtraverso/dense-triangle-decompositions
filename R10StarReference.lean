module

public import R10PhysicalGibbs
public import R10PhysicalStarKL

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def starReplacement (u : V) (s : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (if a = u then -8*s b else 0) +
      (if b = u then -8*s a else 0),
    fun _ _ => add_comm _ _⟩

def starReferenceShift (C : Complex V) (u : V) (s : V → ℝ)
    (p : UnorderedEdge C → ℝ) : UnorderedEdge C → ℝ :=
  starPotentialShift C u (fun e => starReplacement u s e.val-p e)

def starReference (C : Complex V) (u : V) (s : V → ℝ)
    (p : UnorderedEdge C → ℝ) (m : Face C → ℝ) (t : Face C) : ℝ :=
  m t*Real.exp (∑ e, unorderedMatrix C e t*starReferenceShift C u s p e)

/-- The center-edge shifts cancel the original center potentials. The
reference on a face through the center has only one original potential. -/
theorem star_reference_log (C : Complex V) (u : V) (s : V → ℝ)
    (p : UnorderedEdge C → ℝ) (m : Face C → ℝ)
    (hm : ∀ t, 0 < m t)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    {a b : V} (h : C.Tri u a b) :
    Real.log (starReference C u s p m ⟨{u,a,b},h⟩) =
      physicalPotential C p a b-8*(s a+s b) := by
  obtain ⟨hua,hub,hab⟩ := C.tri_adj h
  let δ := starReferenceShift C u s p
  have ha : physicalPotential C δ u a = -8*s a-physicalPotential C p u a := by
    simp [physicalPotential,dite_eq_left hua,δ,starReferenceShift,starPotentialShift,
      starReplacement,Sym2.mem_iff,hua.ne.symm]
  have hb : physicalPotential C δ u b = -8*s b-physicalPotential C p u b := by
    simp [physicalPotential,dite_eq_left hub,δ,starReferenceShift,starPotentialShift,
      starReplacement,Sym2.mem_iff,hub.ne.symm]
  have hab' : physicalPotential C δ a b = 0 := by
    simp [physicalPotential,dite_eq_left hab,δ,starReferenceShift,starPotentialShift,
      Sym2.mem_iff,hua.ne,hub.ne]
  let t : Face C := ⟨{u,a,b},h⟩
  change Real.log (m t*Real.exp (∑ e, unorderedMatrix C e t*δ e)) = _
  rw [Real.log_mul (hm t).ne' (Real.exp_pos _).ne',Real.log_exp,hg t]
  change (∑ e, unorderedMatrix C e ⟨{u,a,b},h⟩*p e) +
    (∑ e, unorderedMatrix C e ⟨{u,a,b},h⟩*δ e) = _
  rw [face_potential_sum C p h,face_potential_sum C δ h,ha,hb,hab']
  ring

/-- The R10 reference is bounded by four on a physical star. -/
theorem star_reference_le_four (C : Complex V) (u : V) (s : V → ℝ)
    (p : UnorderedEdge C → ℝ) (m : Face C → ℝ)
    (hm : ∀ t, 0 < m t)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (hp : ∀ a b, C.graph.Adj a b →
      physicalPotential C p a b ≤ Real.log 4+8*(s a+s b))
    {a b : V} (h : C.Tri u a b) :
    starReference C u s p m ⟨{u,a,b},h⟩ ≤ 4 := by
  have hpos : 0 < starReference C u s p m ⟨{u,a,b},h⟩ := mul_pos (hm _) (Real.exp_pos _)
  apply (Real.log_le_log_iff hpos (by norm_num : (0 : ℝ) < 4)).mp
  rw [star_reference_log C u s p m hm hg h]
  linarith only [hp a b (C.tri_adj h).2.2]

end
end DLP.R10

#print axioms DLP.R10.star_reference_log
#print axioms DLP.R10.star_reference_le_four
