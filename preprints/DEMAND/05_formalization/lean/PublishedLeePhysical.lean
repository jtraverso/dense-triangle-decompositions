module

public import PublishedLeeTransformerHost
public import RequestProject.TypedTriangle.Absorb

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Transformer
open Finset Classical TypedTriangle DLP.Trades Vertex EdgeKind

variable {V A B I : Type} [Fintype V] [Fintype I]

theorem edgeFamily_insert (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (ks : Finset EdgeKind) (k : EdgeKind) :
    edgeFamily l r next (insert k ks) = edgeFamily l r next ks ∪ edgeFamily l r next {k} := by
  ext e
  simp only [edgeFamily, mem_image, Prod.exists, mem_product, mem_insert, mem_univ, and_true,
    mem_union, mem_singleton]
  grind

theorem edgeFamily_disjoint (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hinj : Function.Injective (fun ki : EdgeKind × I => edge l r next ki.1 ki.2))
    {ks js : Finset EdgeKind} (h : Disjoint ks js) :
    Disjoint (edgeFamily l r next ks) (edgeFamily l r next js) := by
  refine disjoint_left.mpr fun e he hj => ?_
  obtain ⟨⟨k, i⟩, hk, hke⟩ := mem_image.mp he
  obtain ⟨⟨q, j⟩, hq, hqe⟩ := mem_image.mp hj
  have heq := @hinj (k,i) (q,j) (hke.trans hqe.symm)
  have hkq : k = q := congrArg Prod.fst heq
  exact disjoint_left.mp h (mem_product.mp hk).1 (hkq ▸ (mem_product.mp hq).1)

omit [Fintype V] in
theorem boundary_left (f : Vertex A B I ↪ V) (l : I → A) (r : I → B)
    (next : Equiv.Perm I) (e : Sym2 V) :
    e ∈ embeddedEdges f (edgeFamily l r next {leftRoot}) ↔
      ∃ i, s(f (left (l i)), f (left (l (next i)))) = e := by
  simp [embeddedEdges, edgeFamily, mem_image, edge]

omit [Fintype V] in
theorem boundary_right (f : Vertex A B I ↪ V) (l : I → A) (r : I → B)
    (next : Equiv.Perm I) (e : Sym2 V) :
    e ∈ embeddedEdges f (edgeFamily l r next {rightRoot}) ↔
      ∃ i, s(f (right (r i)), f (right (r (next i)))) = e := by
  simp [embeddedEdges, edgeFamily, mem_image, edge]

theorem is_transformer [DecidableEq V] (C : Complex V) (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (hL : Function.Injective (fun i => s(l i, l (next i))))
    (hR : Function.Injective (fun i => s(r i, r (next i))))
    (f : Vertex A B I ↪ V) (hf : ∀ m t, t ∈ modes l r next m → t.map f ∈ C.faces) :
    IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (embeddedEdges f (edgeFamily l r next internalKinds))
      (embeddedEdges f (edgeFamily l r next {leftRoot}))
      (embeddedEdges f (edgeFamily l r next {rightRoot})) := by
  have hinj := edge_injective l r next hl hr hL hR
  have hmode (m : Bool) := mode_decomposition C l r next hl hr hL hR f hf m
  simp only [edgeFamily_insert, embeddedEdges, image_union] at hmode
  exact ⟨embeddedEdges_disjoint f (edgeFamily_disjoint l r next hinj (by simp [internalKinds])),
    embeddedEdges_disjoint f (edgeFamily_disjoint l r next hinj (by simp [internalKinds])),
    ⟨_, hmode false⟩, ⟨_, hmode true⟩⟩

omit [Fintype V] in
theorem core_avoids (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (f : Vertex A B I ↪ V) (blocked : Finset V)
    (hf : ∀ i, f (.x i) ∉ blocked ∧ f (.y i) ∉ blocked ∧ f (.z i) ∉ blocked)
    {e : Sym2 V} (he : e ∈ embeddedEdges f (edgeFamily l r next internalKinds)) :
    ∃ v ∈ e, v ∉ blocked := by
  obtain ⟨d, hd, rfl⟩ := mem_image.mp he
  obtain ⟨⟨k,i⟩, hk, rfl⟩ := mem_image.mp hd
  have hmem : k ∈ internalKinds := (mem_product.mp hk).1
  cases k <;> simp_all only [internalKinds, mem_insert, mem_singleton, reduceCtorEq, or_false, false_or]
  all_goals first
    | (refine ⟨f (.x i), ?_, (hf i).1⟩; simp [edge]; done)
    | (refine ⟨f (.x (next i)), ?_, (hf (next i)).1⟩; simp [edge]; done)
    | (refine ⟨f (.y i), ?_, (hf i).2.1⟩; simp [edge]; done)
    | (refine ⟨f (.z i), ?_, (hf i).2.2⟩; simp [edge]; done)

/-- Close a transformer whose right boundary already has a decomposition.
This is the final two-mode operation in Lee, Lemma 4.6. -/
theorem absorb_decomposable_boundary {H : Host V A} {F : Set (Multiset A)}
    {J P Q : Finset (Sym2 V)} (h : IsTransformer H F J P Q)
    (hPQ : Disjoint P Q) (hQ : ∃ D, IsDecomposition H F Q D) : IsAbsorber H F (J ∪ Q) P := by
  obtain ⟨hJP, hJQ, ⟨D, hD⟩, hr⟩ := h
  obtain ⟨E, hE⟩ := hQ
  refine ⟨disjoint_union_left.mpr ⟨hJP, hPQ.symm⟩, hr, ⟨D ∪ E, ?_⟩⟩
  rw [show J ∪ Q ∪ P = (J ∪ P) ∪ Q by ac_rfl]
  exact hD.union hE (disjoint_union_left.mpr ⟨hJQ, hPQ⟩)

end DLP.Published.Lee.Transformer

#print axioms DLP.Published.Lee.Transformer.is_transformer
#print axioms DLP.Published.Lee.Transformer.core_avoids
#print axioms DLP.Published.Lee.Transformer.absorb_decomposable_boundary
