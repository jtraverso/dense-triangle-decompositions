module

public import R15DenseFill

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem embed_fin_four_layer (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V) (k : ℕ)
    (a b c d : Fin k → V) (hspace : (S.card : ℝ)+k ≤ (1-4*d₁)*C.order) :
    ∃ f : Fin k ↪ V, (∀ i, f i ∉ S) ∧
      ∀ i, C.graph.Adj (a i) (f i) ∧ C.graph.Adj (b i) (f i) ∧
        C.graph.Adj (c i) (f i) ∧ C.graph.Adj (d i) (f i) := by
  induction k with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    have hsmall : (S.card : ℝ)+k < (1-4*d₁)*C.order := by
      push_cast at hspace
      linarith
    obtain ⟨f,hf,hfaces⟩ := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      (c ∘ Fin.castSucc) (d ∘ Fin.castSucc) hsmall.le
    let W := S ∪ univ.map f
    have hW : (W.card : ℝ) ≤ S.card+k := by
      have h := card_union_le S (univ.map f)
      simp only [card_map,card_univ,Fintype.card_fin] at h
      exact_mod_cast h
    let j := Fin.last k
    obtain ⟨x,hx,hxa,hxb,hxc,hxd⟩ :=
      Round15.fresh_cone_apex C hd W (hW.trans_lt hsmall) (a j) (b j) (c j) (d j)
    have hxr : x ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      exact hx (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    refine ⟨Fin.Embedding.snoc f hxr,?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.Embedding.snoc_last]; exact fun h => hx (mem_union_left _ h)
      | cast i => rw [Fin.Embedding.snoc_castSucc]; exact hf i
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.Embedding.snoc_last]; exact ⟨hxa,hxb,hxc,hxd⟩
      | cast i => rw [Fin.Embedding.snoc_castSucc]; exact hfaces i

/-- Greedily place a whole layer of ordinary vertices, with four
specified neighbours per index and a single global exclusion set. -/
theorem embed_ordinary_four_layer {I : Type*} [Fintype I] (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (a b c d : I → V) (hspace : (S.card : ℝ)+Fintype.card I ≤ (1-4*d₁)*C.order) :
    ∃ f : I ↪ V, (∀ i, f i ∉ S) ∧
      ∀ i, C.graph.Adj (a i) (f i) ∧ C.graph.Adj (b i) (f i) ∧
        C.graph.Adj (c i) (f i) ∧ C.graph.Adj (d i) (f i) := by
  let e := Fintype.equivFin I
  obtain ⟨f,hf,hfaces⟩ := embed_fin_four_layer C hd S (Fintype.card I)
    (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm) (d ∘ e.symm) hspace
  exact ⟨e.toEmbedding.trans f,fun i => hf (e i),fun i => by simpa using hfaces (e i)⟩

end
end DLP.Round11

#print axioms DLP.Round11.embed_ordinary_four_layer
