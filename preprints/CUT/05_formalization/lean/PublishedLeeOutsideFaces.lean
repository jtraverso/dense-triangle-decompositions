module

public import PublishedLeeInputs
public import DLP.TypedEncoding

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V : Type} [Fintype V]

/-- Keep exactly the faces with a vertex outside the blocked set. -/
def outsideFaces (C : Complex V) (blocked : Finset V) : Complex V where
  graph := C.graph
  faces := C.faces.filter (fun T => ¬ T ⊆ blocked)
  face_valid := fun T ht => C.face_valid T (mem_filter.mp ht).1

theorem outsideFaces_link_lower (C : Complex V) (blocked : Finset V) (u v : V) :
    ((C.link u v).card : ℝ) - blocked.card ≤ (((outsideFaces C blocked).link u v).card : ℝ) := by
  have hsub : C.link u v \ blocked ⊆ (outsideFaces C blocked).link u v := by
    intro w hw
    obtain ⟨hwC, hwB⟩ := mem_sdiff.mp hw
    have ht := C.mem_link.mp hwC
    apply (outsideFaces C blocked).mem_link.mpr
    show {u,v,w} ∈ C.faces.filter (fun T => ¬ T ⊆ blocked)
    exact mem_filter.mpr ⟨ht, fun h => hwB (h (by simp))⟩
  exact (card_sdiff_lower (C.link u v) blocked).trans (by exact_mod_cast card_le_card hsub)

theorem outsideFaces_decomposition (C : Complex V) (blocked : Finset V)
    {E : Finset (Sym2 V)} {D : Finset (Finset V)}
    (h : IsDecomposition (DLP.TypedEncoding.host (outsideFaces C blocked))
      (DLP.TypedEncoding.types (outsideFaces C blocked)) E D) :
    IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) E D ∧
      ∀ T ∈ D, ∃ x ∈ T, x ∉ blocked := by
  have hface (T : Finset V) (ht : T ∈ D) : T ∈ C.faces ∧ ¬ T ⊆ blocked := by
    exact mem_filter.mp ((DLP.TypedEncoding.isAllowed_iff (outsideFaces C blocked) T).mp (h.1 T ht))
  refine ⟨⟨fun T ht => (DLP.TypedEncoding.isAllowed_iff C T).mpr (hface T ht).1, h.2⟩, ?_⟩
  exact fun T ht => not_subset.mp (hface T ht).2

end DLP.Published.Lee

#print axioms DLP.Published.Lee.outsideFaces_link_lower
#print axioms DLP.Published.Lee.outsideFaces_decomposition
