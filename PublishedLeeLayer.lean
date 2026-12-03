module

public import PublishedLeeEmbedding

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem embed_fin_layer (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4) (k : ℕ)
    (pairs : Fin k → List (V × V)) (hsize : ∀ i, (pairs i).length ≤ 4)
    (hlink : ∀ i p, p ∈ pairs i → (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ))
    (blocked : Finset V) (hbudget : (blocked.card + k : ℕ) ≤ 4 * ε * C.order) :
    ∃ f : Fin k ↪ V, (∀ i, f i ∉ blocked) ∧ ∀ i p, p ∈ pairs i → C.Tri p.1 p.2 (f i) := by
  induction k with
  | zero => exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hlt : ((blocked.card + k : ℕ) : ℝ) < ((blocked.card + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : blocked.card + k < blocked.card + (k + 1))
    have hsmall := hlt.trans_le hbudget
    obtain ⟨f, hblocked, hfaces⟩ := ih (fun i => pairs i.castSucc) (fun i => hsize i.castSucc)
      (fun i => hlink i.castSucc) hsmall.le
    let used := blocked ∪ univ.map f
    have hused : (used.card : ℝ) < 4 * ε * C.order := by
      have hc : used.card ≤ blocked.card + k := by
        simpa [used] using card_union_le blocked (univ.map f)
      exact (show (used.card : ℝ) ≤ ((blocked.card + k : ℕ) : ℝ) by exact_mod_cast hc).trans_lt hsmall
    obtain ⟨x, hx, htri⟩ := exists_common_links_list C hε (pairs (Fin.last k))
      (hsize _) (hlink _) used hused
    have hxrange : x ∉ Set.range f := by
      rintro ⟨i, rfl⟩
      exact hx (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
    refine ⟨Fin.Embedding.snoc f hxrange, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.Embedding.snoc_last]; exact fun h => hx (mem_union_left _ h)
      | cast i => rw [Fin.Embedding.snoc_castSucc]; exact hblocked i
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.Embedding.snoc_last]; exact htri
      | cast i => rw [Fin.Embedding.snoc_castSucc]; exact hfaces i

/-- Embed a finite layer whose faces use two vertices already placed in the host. -/
theorem embed_layer {I : Type*} [Fintype I] (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (pairs : I → List (V × V)) (hsize : ∀ i, (pairs i).length ≤ 4)
    (hlink : ∀ i p, p ∈ pairs i → (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ))
    (blocked : Finset V) (hbudget : (blocked.card + Fintype.card I : ℕ) ≤ 4 * ε * C.order) :
    ∃ f : I ↪ V, (∀ i, f i ∉ blocked) ∧ ∀ i p, p ∈ pairs i → C.Tri p.1 p.2 (f i) := by
  let e := Fintype.equivFin I
  obtain ⟨f, hb, hf⟩ := embed_fin_layer C hε (Fintype.card I) (fun i => pairs (e.symm i))
    (fun i => hsize (e.symm i)) (fun i => hlink (e.symm i)) blocked hbudget
  refine ⟨e.toEmbedding.trans f, fun i => hb (e i), fun i p hp => hf (e i) p ?_⟩
  simpa using hp

end DLP.Published.Lee

#print axioms DLP.Published.Lee.embed_layer
