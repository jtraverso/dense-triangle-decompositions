module

public import R08ResourceMonitorDrift
public import R08PhysicalLoss
public import DLP.Trades

@[expose] public section

namespace DLP.Round8
open Finset TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- All edge coordinates incident with a vertex. The possible diagonal
is harmless since legal triangle boundaries are loopless. -/
def physicalVertexStar (v : V) : Finset (Sym2 V) := univ.image (fun u => s(v,u))

theorem physicalVertexStar_card_le (v : V) :
    (physicalVertexStar v).card ≤ Fintype.card V := by
  unfold physicalVertexStar
  exact card_image_le.trans (by rw [card_univ])

theorem mem_physicalVertexStar (v : V) (e : Sym2 V) :
    e ∈ physicalVertexStar v ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [physicalVertexStar,mem_image,mem_univ,true_and,Sym2.eq_iff,Sym2.mem_iff]
    constructor
    · rintro ⟨u,⟨h,_⟩ | ⟨h,_⟩⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨b,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨a,Or.inr ⟨rfl,rfl⟩⟩

/-- A chosen physical triangle removes exactly two incident free edges
at each of its vertices, and zero at every other vertex. -/
theorem physical_triangle_star_card (v : V) {T : Finset V} (hT : T.card = 3) :
    (triEdges T ∩ physicalVertexStar v).card = if v ∈ T then 2 else 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  have hne (u r t : V) (hn : r ≠ t) : s(u,r) ≠ s(u,t) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,h'⟩
    · exact hn h
    · exact hn (h'.trans h)
  by_cases h₁ : v = a
  · subst v
    have he : triEdges ({a,b,c} : Finset V) ∩ physicalVertexStar a = {s(a,b),s(a,c)} := by
      rw [Trades.triEdges_triple hab hac hbc]
      ext e
      simp only [mem_inter,mem_insert,mem_singleton,mem_physicalVertexStar]
      constructor
      · rintro ⟨rfl | rfl | rfl,h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (by simpa [Sym2.mem_iff,hab,hac] using h : False).elim
      · rintro (rfl | rfl) <;> simp
    rw [he,card_pair (hne a b c hbc)]
    simp
  by_cases h₂ : v = b
  · subst v
    have he : triEdges ({a,b,c} : Finset V) ∩ physicalVertexStar b = {s(a,b),s(b,c)} := by
      rw [Trades.triEdges_triple hab hac hbc]
      ext e
      simp only [mem_inter,mem_insert,mem_singleton,mem_physicalVertexStar]
      constructor
      · rintro ⟨rfl | rfl | rfl,h⟩
        · exact Or.inl rfl
        · exact (by simpa [Sym2.mem_iff,hab.symm,hbc] using h : False).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp
    rw [he,card_pair (show s(a,b) ≠ s(b,c) by rw [Sym2.eq_swap (a := a) (b := b)]; exact hne b a c hac)]
    simp
  by_cases h₃ : v = c
  · subst v
    have he : triEdges ({a,b,c} : Finset V) ∩ physicalVertexStar c = {s(a,c),s(b,c)} := by
      rw [Trades.triEdges_triple hab hac hbc]
      ext e
      simp only [mem_inter,mem_insert,mem_singleton,mem_physicalVertexStar]
      constructor
      · rintro ⟨rfl | rfl | rfl,h⟩
        · exact (by simpa [Sym2.mem_iff,hac.symm,hbc.symm] using h : False).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp
    rw [he,card_pair (show s(a,c) ≠ s(b,c) by
      rw [Sym2.eq_swap (a := a) (b := c),Sym2.eq_swap (a := b) (b := c)]
      exact hne c a b hab)]
    simp
  · have he : triEdges ({a,b,c} : Finset V) ∩ physicalVertexStar v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hv := mem_of_mem_triEdges (mem_inter.mp he).1
        ((mem_physicalVertexStar v e).mp (mem_inter.mp he).2)
      simpa [h₁,h₂,h₃] using hv
    simp [he,h₁,h₂,h₃]

end
end DLP.Round8

#print axioms DLP.Round8.physicalVertexStar_card_le
#print axioms DLP.Round8.physical_triangle_star_card
