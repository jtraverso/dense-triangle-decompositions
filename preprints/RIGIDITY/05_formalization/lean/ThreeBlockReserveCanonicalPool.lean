module

public import ThreeBlockReserveCloneTransfer

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- The pool depends on the unordered missing edge alone. Every admissible
third type can contribute, with no dependence on an input triangle. -/
def reserveCanonicalPool (H : Host V I) (F : Set (Multiset I)) (e : Sym2 V) : Finset V :=
  univ.filter (reserveCanonicalCandidate H F e)

theorem reserve_canonical_pool_card {H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} (h : ReserveCloneSupply H F m) (u v : V)
    (hPair : SupportsPair F (H.lab u) (H.lab v)) :
    m ≤ (reserveCanonicalPool H F s(u,v)).card := by
  obtain ⟨k,hType⟩ := hPair
  obtain ⟨_,hu,hv⟩ := SupportsPair.of_triple hType
  let C := reserveClonePool H k {u,v} ∅
  have hC : m ≤ C.card := h k {u,v} ∅ (card_le_two.trans (by decide)) (by simp) (by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hu.symm
    · exact hv.symm)
  refine hC.trans (card_le_card ?_)
  intro a ha
  have ha' : H.lab a = k ∧ ∀ b ∈ ({u,v} : Finset V), H.G.Adj a b := by
    simpa [C, reserveClonePool] using ha
  exact mem_filter.mpr ⟨mem_univ a, ⟨u,v,rfl,
    (ha'.2 u (by simp)).symm, (ha'.2 v (by simp)).symm,
    by simpa only [ha'.1] using hType⟩⟩

#print axioms reserve_canonical_pool_card

end

end DLP.PaperC
