module

public import R10PhysicalLink
public import R10LinkPotential
public import DLP.Trades

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def extensionFace (C : Complex V) (u v : V) (w : V) (hw : w ∈ C.link u v) : Face C :=
  ⟨{u,v,w}, C.mem_link.mp hw⟩

/-- Reindex a fractional row by the actual extension vertices. -/
theorem sum_physical_link (C : Complex V) (u v : V) (huv : C.graph.Adj u v)
    (w : Face C → ℝ) :
    (∑ f : Face C, unorderedMatrix C ⟨s(u,v),mem_edgeFinset.mpr huv⟩ f*w f) =
      ∑ z ∈ (C.link u v).attach, w (extensionFace C u v z.val z.property) := by
  let e : Edge C := ⟨(u,v),huv⟩
  rw [unordered_load C w e]
  unfold Incidence.load
  rw [← sum_filter]
  symm
  apply sum_bij (fun z _ => extensionFace C u v z.val z.property)
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _, by simp [extensionFace,incidence,e]⟩
  · intro z _ y _ hy
    apply Subtype.ext
    have hval := congrArg Subtype.val hy
    change ({u,v,z.val} : Finset V) = {u,v,y.val} at hval
    have hne := C.tri_ne (C.mem_link.mp z.property)
    have hm : z.val ∈ ({u,v,y.val} : Finset V) := by rw [← hval]; simp
    simpa [hne.2.1.symm,hne.2.2.symm] using hm
  · intro f hf
    obtain ⟨z,hz,hfval⟩ := exists_third C e f (mem_filter.mp hf).2
    let a : ↥(C.link u v) := ⟨z,C.mem_link.mpr hz⟩
    exact ⟨a,mem_attach _ _,Subtype.ext hfval.symm⟩
  · intros
    rfl

/-- A potential on unordered host edges, extended by zero on nonedges. -/
def physicalPotential (C : Complex V) (p : UnorderedEdge C → ℝ) (u v : V) : ℝ :=
  if h : C.graph.Adj u v then p ⟨s(u,v),mem_edgeFinset.mpr h⟩ else 0

/-- Each allowed triangle evaluates precisely its three edge potentials. -/
theorem face_potential_sum (C : Complex V) (p : UnorderedEdge C → ℝ)
    {u v z : V} (h : C.Tri u v z) :
    (∑ e, unorderedMatrix C e ⟨{u,v,z},h⟩*p e) =
      physicalPotential C p u v+physicalPotential C p u z+physicalPotential C p v z := by
  obtain ⟨huv,huz,hvz⟩ := C.tri_adj h
  let a : UnorderedEdge C := ⟨s(u,v),mem_edgeFinset.mpr huv⟩
  let b : UnorderedEdge C := ⟨s(u,z),mem_edgeFinset.mpr huz⟩
  let c : UnorderedEdge C := ⟨s(v,z),mem_edgeFinset.mpr hvz⟩
  have hne₁ : a ≠ b := fun he => by
    have := congrArg Subtype.val he
    change s(u,v) = s(u,z) at this
    simp [huz.ne,hvz.ne] at this
  have hne₂ : a ≠ c := fun he => by
    have := congrArg Subtype.val he
    change s(u,v) = s(v,z) at this
    simp [huv.ne,huz.ne] at this
  have hne₃ : b ≠ c := fun he => by
    have := congrArg Subtype.val he
    change s(u,z) = s(v,z) at this
    simp [huv.ne,huz.ne] at this
  have hset (e : UnorderedEdge C) : e.val ∈ triEdges ({u,v,z} : Finset V) ↔
      e ∈ ({a,b,c} : Finset (UnorderedEdge C)) := by
    rw [Trades.triEdges_triple huv.ne huz.ne hvz.ne]
    simp only [mem_insert,mem_singleton]
    have hv (x : UnorderedEdge C) : e.val = x.val ↔ e = x :=
      ⟨Subtype.ext,congrArg Subtype.val⟩
    exact or_congr (hv a) (or_congr (hv b) (hv c))
  have hfilter : (univ.filter fun e : UnorderedEdge C => e.val ∈ triEdges ({u,v,z} : Finset V)) =
      {a,b,c} := by ext e; simp only [mem_filter,mem_univ,true_and]; exact hset e
  calc
    _ = ∑ e ∈ univ.filter (fun e : UnorderedEdge C => e.val ∈ triEdges ({u,v,z} : Finset V)), p e := by
      simp only [sum_filter,unorderedMatrix,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [hfilter,sum_insert (by simp [hne₁,hne₂]),sum_insert (by simp [hne₃]),sum_singleton]
      simp only [physicalPotential,dite_eq_left huv,dite_eq_left huz,dite_eq_left hvz]
      change p a+(p b+p c) = p a+p b+p c
      exact (add_assoc _ _ _).symm

/-- The endpoint-average bound (10.14) for a physical host edge. -/
theorem physical_potential_le_of_star_bounds (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hm : ∀ t, 0 < m t) (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (u v : V) (huv : C.graph.Adj u v) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu : ∑ z ∈ C.nbrs u, |physicalPotential C p u z| ≤ C.order*s₁)
    (hv : ∑ z ∈ C.nbrs v, |physicalPotential C p v z| ≤ C.order*s₂) :
    physicalPotential C p u v ≤ Real.log 4+8*(s₁+s₂) := by
  let e : UnorderedEdge C := ⟨s(u,v),mem_edgeFinset.mpr huv⟩
  have hF : (11/20 : ℝ)*C.order ≤ ((C.link u v).card : ℝ) := by
    have hrow := unordered_row_sum_lower C hC h₂ hregion e
    have hsum := sum_physical_link C u v huv (fun _ => 1)
    simp only [mul_one,sum_const,card_attach,nsmul_eq_mul,mul_one] at hsum
    exact hrow.trans_eq hsum
  have hs (w : V) (hw : w ∈ C.link u v) :
      Real.exp (physicalPotential C p u v+physicalPotential C p u w+
        physicalPotential C p v w) = m (extensionFace C u v w hw) := by
    have ht : C.Tri u v w := C.mem_link.mp hw
    rw [← face_potential_sum C p ht,← hg,Real.exp_log (hm _)]
    rfl
  apply potential_le_log_four_of_endpoint_budgets (C.link u v)
    (physicalPotential C p u) (physicalPotential C p v) (physicalPotential C p u v)
    (C.order_pos u) hs₁ hs₂ hF
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_left) (fun _ _ _ => abs_nonneg _)).trans hu
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_right) (fun _ _ _ => abs_nonneg _)).trans hv
  · calc
      _ = ∑ z ∈ (C.link u v).attach, Real.exp (physicalPotential C p u v+
          physicalPotential C p u z.val+physicalPotential C p v z.val) :=
        (sum_attach (C.link u v) (fun z => Real.exp (physicalPotential C p u v+
          physicalPotential C p u z+physicalPotential C p v z))).symm
      _ = ∑ z ∈ (C.link u v).attach, m (extensionFace C u v z.val z.property) :=
        sum_congr rfl (fun z _ => hs z.val z.property)
      _ ≤ C.order := le_of_eq ((sum_physical_link C u v huv m).symm.trans (hmLoad e))

end
end DLP.R10

#print axioms DLP.R10.sum_physical_link
#print axioms DLP.R10.face_potential_sum
#print axioms DLP.R10.physical_potential_le_of_star_bounds
