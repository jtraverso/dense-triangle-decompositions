module

public import R11CatalogueModes
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

/-- Each bit records whether the corresponding edge of the original
triangle is routed or belongs to the preserved reserve. -/
abbrev TriangleRouteMask := Bool × Bool × Bool

def TriangleRouteMask.active (m : TriangleRouteMask) (i : Fin 3) : Bool :=
  ![m.1,m.2.1,m.2.2] i

def TriangleRouteMask.width (m : TriangleRouteMask) (i : Fin 3) : ℕ :=
  if m.active i then 4 else 1

def TriangleRouteMask.length (m : TriangleRouteMask) : ℕ := ∑ i, m.width i

abbrev TriangleRouteMask.Slot (m : TriangleRouteMask) := Σ i : Fin 3, Fin (m.width i)

private theorem TriangleRouteMask.width_pos (m : TriangleRouteMask) (i : Fin 3) : 0 < m.width i := by
  unfold TriangleRouteMask.width
  split_ifs <;> decide

private theorem TriangleRouteMask.width_le (m : TriangleRouteMask) (i : Fin 3) : m.width i ≤ 4 := by
  unfold TriangleRouteMask.width
  split_ifs <;> decide

private def TriangleRouteMask.next (m : TriangleRouteMask) (ij : m.Slot) : m.Slot :=
  if h : ij.2.val+1 < m.width ij.1 then ⟨ij.1,⟨ij.2.val+1,h⟩⟩
  else ⟨finRotate 3 ij.1,⟨0,m.width_pos _⟩⟩

private def TriangleRouteMask.number (m : TriangleRouteMask) : m.Slot ≃ Fin m.length :=
  finSigmaFinEquiv

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem TriangleRouteMask.number_next (m : TriangleRouteMask) :
    ∀ i : m.Slot, m.number (m.next i) = finRotate m.length (m.number i) := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> decide

theorem triangle_route_mask_length (m : TriangleRouteMask) :
    m.length = 3 ∨ m.length = 6 ∨ m.length = 9 ∨ m.length = 12 := by
  obtain ⟨a,b,c⟩ := m
  cases a <;> cases b <;> cases c <;> decide

noncomputable section
open Classical

variable {V : Type*}

private def slotVertex (u : V) (p : FourEdgeRoute V) : ℕ → V
  | 0 => u
  | 1 => p.x
  | 2 => p.y
  | _ => p.z

private theorem slot_aux (u : V) (p : FourEdgeRoute V) {j : ℕ} (hj : j ≠ 0) (hj' : j < 4) :
    slotVertex u p j ∈ p.aux := by
  interval_cases j <;> simp_all [slotVertex,FourEdgeRoute.aux]

private theorem slot_inj (p : FourEdgeRoute V) (h : [p.u,p.x,p.y,p.z,p.v].Nodup)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (he : slotVertex p.u p i = slotVertex p.u p j) : i = j := by
  have hh : [p.u,p.x,p.y,p.z].Nodup := List.Nodup.of_append_left (l₂ := [p.v]) h
  have get (k : ℕ) (hk : k < 4) : ([p.u,p.x,p.y,p.z] : List V)[k]'(by simpa using hk) = slotVertex p.u p k := by
    interval_cases k <;> rfl
  exact (hh.getElem_inj_iff (hi := hi) (hj := hj)).mp ((get i hi).trans (he.trans (get j hj).symm))

private def slotEdge (m : TriangleRouteMask) (x : Fin 3 → V) (p : Fin 3 → FourEdgeRoute V)
    (i : Fin 3) (j : Fin (m.width i)) : Sym2 V :=
  s(slotVertex (x i) (p i) j.val,
    if j.val+1 < m.width i then slotVertex (x i) (p i) (j.val+1) else x (finRotate 3 i))

private theorem slot_edge_image (m : TriangleRouteMask) (x : Fin 3 → V) (p : Fin 3 → FourEdgeRoute V)
    (i : Fin 3) (hp : m.active i = true → (p i).u = x i ∧ (p i).v = x (finRotate 3 i)) :
    univ.image (slotEdge m x p i) =
      if m.active i then (p i).edges else {s(x i,x (finRotate 3 i))} := by
  by_cases hm : m.active i = true
  · have hw : m.width i = 4 := by simp [TriangleRouteMask.width,hm]
    obtain ⟨hu,hv⟩ := hp hm
    rw [ite_eq_left hm]
    ext e
    simp only [mem_image,mem_univ,true_and,FourEdgeRoute.edges,hu,hv,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      have hj : j.val < 4 := j.isLt.trans_le hw.le
      have hj' : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
      rcases hj' with h | h | h | h <;> simp [slotEdge,slotVertex,hw,h]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨0,by omega⟩,by simp [slotEdge,slotVertex,hw]⟩
      · exact ⟨⟨1,by omega⟩,by simp [slotEdge,slotVertex,hw]⟩
      · exact ⟨⟨2,by omega⟩,by simp [slotEdge,slotVertex,hw]⟩
      · exact ⟨⟨3,by omega⟩,by simp [slotEdge,slotVertex,hw]⟩
  · have hw : m.width i = 1 := by simp [TriangleRouteMask.width,hm]
    rw [ite_eq_right hm]
    ext e
    simp only [mem_image,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      have hj : j.val < 1 := j.isLt.trans_le hw.le
      have hz : j.val = 0 := by omega
      simp [slotEdge,slotVertex,hw,hz]
    · rintro rfl
      exact ⟨⟨0,by omega⟩,by simp [slotEdge,slotVertex,hw]⟩

set_option maxHeartbeats 2300000 in
/-- Expanding the routed edges of a triangle gives a simple cycle with
the prescribed physical edge set, for all eight masks of preserved edges. -/
theorem expanded_catalogue_cycle (m : TriangleRouteMask) (x : Fin 3 ↪ V) (p : Fin 3 → FourEdgeRoute V)
    (S : Finset V) (hx : ∀ i, x i ∈ S)
    (hp : ∀ i, m.active i = true →
      (p i).u = x i ∧ (p i).v = x (finRotate 3 i) ∧
      [(p i).u,(p i).x,(p i).y,(p i).z,(p i).v].Nodup ∧ Disjoint (p i).aux S)
    (hd : ∀ i j, i ≠ j → m.active i = true → m.active j = true → Disjoint (p i).aux (p j).aux) :
    ∃ L : Fin m.length ↪ V,
      univ.image (fun j => s(L j,L (finRotate m.length j))) =
        univ.biUnion (fun i => if m.active i then (p i).edges else {s(x i,x (finRotate 3 i))}) := by
  let f (ij : m.Slot) := slotVertex (x ij.1) (p ij.1) ij.2.val
  have hactive (ij : m.Slot) (h : ij.2.val ≠ 0) : m.active ij.1 = true := by
    by_contra hn
    have hw : m.width ij.1 = 1 := by simp [TriangleRouteMask.width,hn]
    have hi := ij.2.isLt
    omega
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hj := j.isLt.trans_le (m.width_le i)
    have hl := l.isLt.trans_le (m.width_le k)
    change slotVertex (x i) (p i) j.val = slotVertex (x k) (p k) l.val at he
    by_cases hik : i = k
    · subst k
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      by_cases ha : m.active i = true
      · obtain ⟨hu,_,hn,_⟩ := hp i ha
        rw [← hu] at he
        exact slot_inj (p i) hn hj hl he
      · have hw : m.width i = 1 := by simp [TriangleRouteMask.width,ha]
        have hj := j.isLt
        have hl := l.isLt
        omega
    · exfalso
      by_cases h₀ : j.val = 0 <;> by_cases h₁ : l.val = 0
      · exact hik (x.injective (by simpa [h₀,h₁,slotVertex] using he))
      · rw [h₀,slotVertex] at he
        exact Finset.disjoint_left.mp (hp k (hactive ⟨k,l⟩ h₁)).2.2.2
          (slot_aux _ _ h₁ hl) (he ▸ hx i)
      · rw [h₁,slotVertex] at he
        exact Finset.disjoint_left.mp (hp i (hactive ⟨i,j⟩ h₀)).2.2.2
          (slot_aux _ _ h₀ hj) (he.symm ▸ hx k)
      · exact Finset.disjoint_left.mp (hd i k hik (hactive ⟨i,j⟩ h₀) (hactive ⟨k,l⟩ h₁))
          (slot_aux _ _ h₀ hj) (he.symm ▸ slot_aux _ _ h₁ hl)
  let L := m.number.symm.toEmbedding.trans (⟨f,hf⟩ : m.Slot ↪ V)
  have hL (j : m.Slot) : L (m.number j) = f j := by simp [L]
  have hN (j : m.Slot) : L (finRotate m.length (m.number j)) = f (m.next j) := by
    rw [← m.number_next,hL]
  have he (i : Fin 3) (j : Fin (m.width i)) :
      s(L (m.number ⟨i,j⟩),L (finRotate m.length (m.number ⟨i,j⟩))) = slotEdge m x p i j := by
    rw [hL,hN]
    by_cases hh : j.val+1 < m.width i <;>
      simp [f,TriangleRouteMask.next,slotEdge,hh,slotVertex]
  refine ⟨L,?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    obtain ⟨⟨i,j⟩,rfl⟩ := m.number.surjective a
    rw [he] at ha
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    rw [← slot_edge_image m x p i (fun h => ⟨(hp i h).1,(hp i h).2.1⟩)]
    exact mem_image.mpr ⟨j,mem_univ _,ha⟩
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [← slot_edge_image m x p i (fun h => ⟨(hp i h).1,(hp i h).2.1⟩)] at hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨m.number ⟨i,j⟩,mem_univ _,(he i j).trans hj⟩

end
end DLP.Round11

#print axioms DLP.Round11.triangle_route_mask_length
#print axioms DLP.Round11.expanded_catalogue_cycle
