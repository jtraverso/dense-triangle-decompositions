module

public import PublishedLeeTransformer
public import PublishedLeeLayer
public import DLP.TypedEncoding

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Transformer
open Finset Classical DLP.Trades TypedTriangle

variable {V A B I : Type} [Fintype V] [DecidableEq V] [Fintype I]

private theorem budget_mono {blocked used : Finset V} {k p : ℕ} {b : ℝ}
    (hc : used.card ≤ blocked.card + k) (hp : k + p ≤ 3 * p)
    (hb : ((blocked.card + 3 * p : ℕ) : ℝ) ≤ b) : ((used.card + p : ℕ) : ℝ) ≤ b := by
  exact (show ((used.card + p : ℕ) : ℝ) ≤ ((blocked.card + 3*p : ℕ) : ℝ) by
    exact_mod_cast (show used.card + p ≤ blocked.card + 3*p by omega)).trans hb

/-- The three successive layers of the cycle transformer request respectively
two, two and four faces per new vertex. Both physical modes use this embedding. -/
theorem embed_transformer_with_stock (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (blocked : Finset V) (hL : ∀ a, L a ∈ blocked) (hR : ∀ b, R b ∈ blocked)
    (hb : ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ f : Vertex A B I ↪ V,
      (∀ a, f (.left a) = L a) ∧ (∀ b, f (.right b) = R b) ∧
      (∀ i, f (.x i) ∉ blocked ∧ f (.y i) ∉ blocked ∧ f (.z i) ∉ blocked) ∧
      (∀ m t, t ∈ modes l r next m → t.map f ∈ C.faces) ∧
      ∃ W : Finset V, blocked ⊆ W ∧ W.card ≤ blocked.card + 3 * Fintype.card I ∧
        ∀ v, f v ∈ W := by
  let xp (i : I) : List (V × V) := [(L (l (next.symm i)), L (l i)), (R (r (next.symm i)), R (r i))]
  have hxlink : ∀ i p, p ∈ xp i → (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ) := by
    intro i p hp
    simp only [xp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hlink _ _ (L.injective.ne (by simpa using hl (next.symm i)))
    · exact hlink _ _ (R.injective.ne (by simpa using hr (next.symm i)))
  obtain ⟨X, hX, hXt⟩ := embed_layer C hε xp (by intro i; simp [xp]) hxlink blocked
    (budget_mono (k := 0) (by omega) (by omega) hb)
  let blockedX := blocked ∪ univ.map X
  have hblockedX : blockedX.card ≤ blocked.card + Fintype.card I := by
    simpa [blockedX] using card_union_le blocked (univ.map X)
  have hXR (i : I) (b : B) : R b ≠ X i := fun e => hX i (e ▸ hR b)
  have hXL (i : I) (a : A) : L a ≠ X i := fun e => hX i (e ▸ hL a)
  let yp (i : I) : List (V × V) := [(L (l i), X i), (R (r i), X i)]
  have hylink : ∀ i p, p ∈ yp i → (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ) := by
    intro i p hp
    simp only [yp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hlink _ _ (hXL i (l i))
    · exact hlink _ _ (hXR i (r i))
  obtain ⟨Y, hYall, hYt⟩ := embed_layer C hε yp (by intro i; simp [yp]) hylink blockedX
    (budget_mono hblockedX (by omega) hb)
  have hY (i : I) : Y i ∉ blocked := fun h => hYall i (mem_union_left _ h)
  have hYR (i : I) (b : B) : R b ≠ Y i := fun e => hY i (e ▸ hR b)
  have hYL (i : I) (a : A) : L a ≠ Y i := fun e => hY i (e ▸ hL a)
  let blockedXY := blockedX ∪ univ.map Y
  have hblockedXY : blockedXY.card ≤ blocked.card + 2 * Fintype.card I := by
    have h : blockedXY.card ≤ blockedX.card + Fintype.card I := by
      simpa [blockedXY] using card_union_le blockedX (univ.map Y)
    omega
  let zp (i : I) : List (V × V) :=
    [(L (l i), Y i), (R (r i), Y i), (L (l i), X (next i)), (R (r i), X (next i))]
  have hzlink : ∀ i p, p ∈ zp i → (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ) := by
    intro i p hp
    simp only [zp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hlink _ _ (hYL i (l i))
    · exact hlink _ _ (hYR i (r i))
    · exact hlink _ _ (hXL (next i) (l i))
    · exact hlink _ _ (hXR (next i) (r i))
  obtain ⟨Z, hZall, hZt⟩ := embed_layer C hε zp (by intro i; simp [zp]) hzlink blockedXY
    (budget_mono hblockedXY (by omega) hb)
  have hZ (i : I) : Z i ∉ blocked := fun h => hZall i (mem_union_left _ (mem_union_left _ h))
  have hZR (i : I) (b : B) : R b ≠ Z i := fun e => hZ i (e ▸ hR b)
  have hZL (i : I) (a : A) : L a ≠ Z i := fun e => hZ i (e ▸ hL a)
  have hXY (i j : I) : X i ≠ Y j := fun e => hYall j
    (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, e⟩))
  have hXZ (i j : I) : X i ≠ Z j := fun e => hZall j
    (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, e⟩)))
  have hYZ (i j : I) : Y i ≠ Z j := fun e => hZall j
    (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, e⟩))
  let f : Vertex A B I → V
    | .left a => L a
    | .right b => R b
    | .x i => X i
    | .y i => Y i
    | .z i => Z i
  have hf : Function.Injective f := by
    intro u v e
    cases u <;> cases v <;> simp only [f] at e <;> first
      | exact congrArg Vertex.left (L.injective e)
      | exact congrArg Vertex.right (R.injective e)
      | exact congrArg Vertex.x (X.injective e)
      | exact congrArg Vertex.y (Y.injective e)
      | exact congrArg Vertex.z (Z.injective e)
      | exact (hLR _ _ e).elim
      | exact (hLR _ _ e.symm).elim
      | exact (hXL _ _ e).elim
      | exact (hXL _ _ e.symm).elim
      | exact (hXR _ _ e).elim
      | exact (hXR _ _ e.symm).elim
      | exact (hYL _ _ e).elim
      | exact (hYL _ _ e.symm).elim
      | exact (hYR _ _ e).elim
      | exact (hYR _ _ e.symm).elim
      | exact (hZL _ _ e).elim
      | exact (hZL _ _ e.symm).elim
      | exact (hZR _ _ e).elim
      | exact (hZR _ _ e.symm).elim
      | exact (hXY _ _ e).elim
      | exact (hXY _ _ e.symm).elim
      | exact (hXZ _ _ e).elim
      | exact (hXZ _ _ e.symm).elim
      | exact (hYZ _ _ e).elim
      | exact (hYZ _ _ e.symm).elim
  let W := blockedXY ∪ univ.map Z
  have hWcard : W.card ≤ blocked.card + 3 * Fintype.card I := by
    have h : W.card ≤ blockedXY.card + Fintype.card I := by
      simpa [W] using card_union_le blockedXY (univ.map Z)
    omega
  have hW (v : Vertex A B I) : f v ∈ W := by
    cases v with
    | left a => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hL a)))
    | right b => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hR b)))
    | x i => exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩)))
    | y i => exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
    | z i => exact mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hsub : blocked ⊆ W := subset_union_left.trans (subset_union_left.trans subset_union_left)
  refine ⟨⟨f, hf⟩, fun _ => rfl, fun _ => rfl, fun i => ⟨hX i, hY i, hZ i⟩, ?_, ⟨W, hsub, hWcard, hW⟩⟩
  intro m t ht
  obtain ⟨⟨slot, i⟩, _, rfl⟩ := mem_image.mp ht
  have hxl := hXt (next i) _ (by simp [xp] : (L (l (next.symm (next i))), L (l (next i))) ∈ xp (next i))
  have hxr := hXt (next i) _ (by simp [xp] : (R (r (next.symm (next i))), R (r (next i))) ∈ xp (next i))
  have hyl := hYt i _ (by simp [yp] : (L (l i), X i) ∈ yp i)
  have hyr := hYt i _ (by simp [yp] : (R (r i), X i) ∈ yp i)
  have hzl := hZt i _ (by simp [zp] : (L (l i), Y i) ∈ zp i)
  have hzr := hZt i _ (by simp [zp] : (R (r i), Y i) ∈ zp i)
  have hznl := hZt i _ (by simp [zp] : (L (l i), X (next i)) ∈ zp i)
  have hznr := hZt i _ (by simp [zp] : (R (r i), X (next i)) ∈ zp i)
  cases m <;> cases slot <;> simp only [triangle, map_insert, map_singleton, Function.Embedding.coeFn_mk, f]
  · simpa [Complex.Tri] using hxl
  · exact hzl
  · exact hyr
  · exact (C.tri_swap_right _ _ _).mp hznr
  · simpa [Complex.Tri] using hxr
  · exact hzr
  · exact hyl
  · exact (C.tri_swap_right _ _ _).mp hznl

/-- Place a transformer while preserving its two prescribed roots. -/
theorem embed_transformer (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (blocked : Finset V) (hL : ∀ a, L a ∈ blocked) (hR : ∀ b, R b ∈ blocked)
    (hb : ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ f : Vertex A B I ↪ V,
      (∀ a, f (.left a) = L a) ∧ (∀ b, f (.right b) = R b) ∧
      (∀ i, f (.x i) ∉ blocked ∧ f (.y i) ∉ blocked ∧ f (.z i) ∉ blocked) ∧
      ∀ m t, t ∈ modes l r next m → t.map f ∈ C.faces := by
  obtain ⟨f, hl', hr', hf, hfaces, _⟩ := embed_transformer_with_stock C hε hlink l r next hl hr L R hLR blocked hL hR hb
  exact ⟨f, hl', hr', hf, hfaces⟩

/-- Each mode is a decomposition into allowed faces after embedding. -/
theorem mode_decomposition (C : Complex V) (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (hL : Function.Injective (fun i => s(l i, l (next i))))
    (hR : Function.Injective (fun i => s(r i, r (next i))))
    (f : Vertex A B I ↪ V) (hf : ∀ m t, t ∈ modes l r next m → t.map f ∈ C.faces)
    (m : Bool) :
    IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (embeddedEdges f (edgeFamily l r next (insert (selectedRoot m) internalKinds)))
      ((modes l r next m).image (fun t => t.map f)) := by
  have h := decomposition_embedding f (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
    (mode_disjoint l r next hl hr hL hR m) (mode_cover l r next hl hr m)
    (fun t ht => (DLP.TypedEncoding.isAllowed_iff C _).mpr (hf m t ht))
  convert h using 1
  ext t
  simp

end DLP.Published.Lee.Transformer

#print axioms DLP.Published.Lee.Transformer.embed_transformer
#print axioms DLP.Published.Lee.Transformer.embed_transformer_with_stock
#print axioms DLP.Published.Lee.Transformer.mode_decomposition
