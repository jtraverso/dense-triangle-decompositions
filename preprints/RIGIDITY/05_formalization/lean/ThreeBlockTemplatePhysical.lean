module

public import RequestProject.TypedTriangle.Basic

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V]

/-- Physical edge incidence agrees with the sum over completing vertices.
There is one term per allowed triangle through the unordered edge. -/
theorem template_physical_incidence (H : Host V I) (F : Set (Multiset I))
    (g : Finset V → ℝ) {u v : V} (huv : u ≠ v) :
    (∑ T ∈ (allowed H F).filter (fun T => s(u,v) ∈ triEdges T), g T) =
      ∑ w : V, if IsAllowed H F {u,v,w} then g {u,v,w} else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun w _ => ({u,v,w} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    have ha := (mem_filter.mp hw).2
    have he : s(u,v) ∈ triEdges ({u,v,w} : Finset V) := by
      simp [triEdges, huv]
    simp [allowed, ha, he]
  · intro a ha b hb he
    obtain ⟨_, hau, hav⟩ := distinct_of_card_three (mem_filter.mp ha).2.1
    have ham : a ∈ ({u,v,b} : Finset V) := by rw [← he]; simp
    simpa [hau.symm, hav.symm] using ham
  · intro T hT
    have ha : IsAllowed H F T := (mem_filter.mp (mem_filter.mp hT).1).2
    have he : u ∈ T ∧ v ∈ T := by
      exact mk_mem_sym2_iff.mp (mem_filter.mp (mem_filter.mp hT).2).1
    have hp : ({u,v} : Finset V) ⊆ T := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact he.1
      · exact he.2
    have hd : (T \ {u,v}).card = 1 := by
      rw [card_sdiff_of_subset hp, ha.1]
      simp [huv]
    obtain ⟨w, hw⟩ := card_eq_one.mp hd
    have hface : ({u,v,w} : Finset V) = T := by
      calc
        ({u,v,w} : Finset V) = (T \ {u,v}) ∪ {u,v} := by
          rw [hw]
          ext a
          simp only [mem_insert, mem_singleton, mem_union]
          tauto
        _ = T := sdiff_union_of_subset hp
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, by rwa [hface]⟩, hface⟩

omit [Fintype V] in
/-- Swap and rotation generate the six readings of a triangle. Hence a
weight with these two symmetries descends to the unordered triangle. -/
theorem template_unorder_face (g : V → V → V → ℝ)
    (hs : ∀ a b c, g b a c = g a b c) (hr : ∀ a b c, g b c a = g a b c)
    {a b c d e f : V} (he : ({a,b,c} : Finset V) = {d,e,f})
    (hcard : ({a,b,c} : Finset V).card = 3) :
    g a b c = g d e f := by
  have hc : ({d,e,f} : Finset V).card = 3 := by rwa [← he]
  obtain ⟨hd₁, hd₂, hd₃⟩ := distinct_of_card_three hc
  have hx (x : V) (hx : x ∈ ({d,e,f} : Finset V)) : x = a ∨ x = b ∨ x = c := by
    rw [← he] at hx
    simpa only [mem_insert, mem_singleton] using hx
  have hd := hx d (by simp)
  have he' := hx e (by simp)
  have hf := hx f (by simp)
  have h₁ : g b a c = g a b c := hs a b c
  have h₂ : g b c a = g a b c := hr a b c
  have h₃ : g c a b = g a b c := (hr b c a).trans h₂
  have h₄ : g a c b = g a b c := (hs c a b).trans h₃
  have h₅ : g c b a = g a b c := (hs b c a).trans h₂
  rcases hd with rfl | rfl | rfl <;>
    rcases he' with rfl | rfl | rfl <;>
    rcases hf with rfl | rfl | rfl <;>
    first | contradiction | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm |
      exact h₄.symm | exact h₅.symm

/-- Read a symmetric ordered weight on an unordered set of three vertices. -/
noncomputable def templatePhysicalFaceWeight (g : V → V → V → ℝ) (T : Finset V) : ℝ :=
  if h : ∃ p : V × V × V, ({p.1,p.2.1,p.2.2} : Finset V) = T then
    g h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

theorem templatePhysicalFaceWeight_apply (g : V → V → V → ℝ)
    (hs : ∀ a b c, g b a c = g a b c) (hr : ∀ a b c, g b c a = g a b c)
    {a b c : V} (hcard : ({a,b,c} : Finset V).card = 3) :
    templatePhysicalFaceWeight g {a,b,c} = g a b c := by
  unfold templatePhysicalFaceWeight
  split_ifs with h
  · exact (template_unorder_face g hs hr h.choose_spec.symm hcard).symm
  · exact (h ⟨(a,b,c), rfl⟩).elim

#print axioms template_physical_incidence
#print axioms template_unorder_face
#print axioms templatePhysicalFaceWeight_apply

end

end DLP.PaperC
