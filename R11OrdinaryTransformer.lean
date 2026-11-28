module

public import R11OrdinaryLayer
public import PublishedLeeTransformer
public import DLP.TypedEncoding
public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle Trades
open DLP.Published.Lee.Transformer

noncomputable section
open Classical

variable {V A B I : Type} [Fintype V] [Fintype I]

def ordinaryComplex (C : Complex V) : Complex V :=
  ⟨C.graph,C.graph.cliqueFinset 3,fun _ h => mem_cliqueFinset_iff.mp h⟩

omit [Fintype V] in
private theorem layer_budget {S W : Finset V} {s : ℝ} {k p : ℕ}
    (hW : W.card ≤ S.card+k) (hp : k+p ≤ 3*p) (hs : (S.card : ℝ)+3*p ≤ s) :
    (W.card : ℝ)+p ≤ s := by
  have h : W.card+p ≤ S.card+3*p := by omega
  exact (show (W.card : ℝ)+p ≤ S.card+3*p by exact_mod_cast h).trans hs

set_option maxHeartbeats 1200000 in
/-- The three layers in the cycle transformer use at most four specified
graph neighbours each. In the ordinary skeleton they can therefore be
placed with the four-neighbour margin, including repeated root vertices. -/
theorem embed_ordinary_transformer_modes (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (hLe : ∀ i, C.graph.Adj (L (l i)) (L (l (next i))))
    (hRe : ∀ i, C.graph.Adj (R (r i)) (R (r (next i))))
    (S : Finset V) (hL : ∀ a, L a ∈ S) (hR : ∀ b, R b ∈ S)
    (hs : (S.card : ℝ)+3*Fintype.card I ≤ (1-4*d₁)*C.order) :
    ∃ f : Vertex A B I ↪ V,
      (∀ a, f (.left a) = L a) ∧ (∀ b, f (.right b) = R b) ∧
      (∀ i, f (.x i) ∉ S ∧ f (.y i) ∉ S ∧ f (.z i) ∉ S) ∧
      (∀ m T, T ∈ modes l r next m → T.map f ∈ (ordinaryComplex C).faces) ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+3*Fintype.card I ∧ ∀ v, f v ∈ W := by
  let p := Fintype.card I
  obtain ⟨X,hX,hXa⟩ := embed_ordinary_four_layer C hd S
    (fun i => L (l (next.symm i))) (L ∘ l) (fun i => R (r (next.symm i))) (R ∘ r)
    (layer_budget (k := 0) (by omega) (by omega) hs)
  let W₁ := S ∪ univ.map X
  have hW₁ : W₁.card ≤ S.card+p := by simpa [W₁,p] using card_union_le S (univ.map X)
  obtain ⟨Y,hY,hYa⟩ := embed_ordinary_four_layer C hd W₁ (L ∘ l) (R ∘ r) X X
    (layer_budget hW₁ (by omega) hs)
  let W₂ := W₁ ∪ univ.map Y
  have hW₂ : W₂.card ≤ S.card+2*p := by
    have hh : W₂.card ≤ W₁.card+p := by simpa [W₂,p] using card_union_le W₁ (univ.map Y)
    omega
  obtain ⟨Z,hZ,hZa⟩ := embed_ordinary_four_layer C hd W₂ (L ∘ l) (R ∘ r) Y (X ∘ next)
    (layer_budget hW₂ (by omega) hs)
  have hY₀ (i : I) : Y i ∉ S := fun h => hY i (mem_union_left _ h)
  have hZ₀ (i : I) : Z i ∉ S := fun h => hZ i (mem_union_left _ (mem_union_left _ h))
  have hXL (i : I) (a : A) : L a ≠ X i := fun e => hX i (e ▸ hL a)
  have hXR (i : I) (b : B) : R b ≠ X i := fun e => hX i (e ▸ hR b)
  have hYL (i : I) (a : A) : L a ≠ Y i := fun e => hY₀ i (e ▸ hL a)
  have hYR (i : I) (b : B) : R b ≠ Y i := fun e => hY₀ i (e ▸ hR b)
  have hZL (i : I) (a : A) : L a ≠ Z i := fun e => hZ₀ i (e ▸ hL a)
  have hZR (i : I) (b : B) : R b ≠ Z i := fun e => hZ₀ i (e ▸ hR b)
  have hXY (i j : I) : X i ≠ Y j := fun e => hY j (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,e⟩))
  have hXZ (i j : I) : X i ≠ Z j := fun e =>
    hZ j (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,e⟩)))
  have hYZ (i j : I) : Y i ≠ Z j := fun e => hZ j (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,e⟩))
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
  let W := W₂ ∪ univ.map Z
  refine ⟨⟨f,hf⟩,fun _ => rfl,fun _ => rfl,fun i => ⟨hX i,hY₀ i,hZ₀ i⟩,?_,W,?_,?_,?_⟩
  · intro m T hT
    obtain ⟨⟨slot,i⟩,_,rfl⟩ := mem_image.mp hT
    apply mem_cliqueFinset_iff.mpr
    have hN := hXa (next i)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hN
    have hY' := hYa i
    have hZ' := hZa i
    cases m <;> cases slot <;>
      simp only [triangle,map_insert,map_singleton,Function.Embedding.coeFn_mk,f] <;>
      apply is3Clique_triple_iff.mpr
    · exact ⟨hLe i,hN.1,hN.2.1⟩
    · exact ⟨hY'.1,hZ'.1,hZ'.2.2.1⟩
    · exact ⟨(hXa i).2.2.2,hY'.2.1,hY'.2.2.1⟩
    · exact ⟨hZ'.2.1,hN.2.2.1,(hZ'.2.2.2).symm⟩
    · exact ⟨hRe i,hN.2.2.1,hN.2.2.2⟩
    · exact ⟨hY'.2.1,hZ'.2.1,hZ'.2.2.1⟩
    · exact ⟨(hXa i).2.1,hY'.1,hY'.2.2.1⟩
    · exact ⟨hZ'.1,hN.1,(hZ'.2.2.2).symm⟩
  · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  · have h : W.card ≤ W₂.card+p := by simpa [W,p] using card_union_le W₂ (univ.map Z)
    change W.card ≤ S.card+3*p
    omega
  · intro v
    cases v with
    | left a => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hL a)))
    | right b => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hR b)))
    | x i => exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))
    | y i => exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    | z i => exact mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

set_option maxHeartbeats 1200000 in
/-- Physical ordinary transformer with both modes and a private edge
budget. Every internal edge uses a newly placed vertex. -/
theorem ordinary_cycle_transformer_support (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (hLe : ∀ i, C.graph.Adj (L (l i)) (L (l (next i))))
    (hRe : ∀ i, C.graph.Adj (R (r i)) (R (r (next i))))
    (hLi : Function.Injective (fun i => s(l i,l (next i))))
    (hRi : Function.Injective (fun i => s(r i,r (next i))))
    (S : Finset V) (hL : ∀ a, L a ∈ S) (hR : ∀ b, R b ∈ S)
    (hs : (S.card : ℝ)+3*Fintype.card I ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset I).image (fun i => s(L (l i),L (l (next i))))
    let Q := (univ : Finset I).image (fun i => s(R (r i),R (r (next i))))
    ∃ J : Finset (Sym2 V), J.card ≤ 11*Fintype.card I ∧
      IsTransformer (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) J P Q ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+3*Fintype.card I ∧
        (∀ e ∈ J, ∀ v ∈ e, v ∈ W) ∧ (∀ e ∈ J, ∃ v ∈ e, v ∉ S) ∧
        ∀ e ∈ J, ∀ v ∈ e, v ∈ S → (∃ a, v = L a) ∨ ∃ b, v = R b := by
  intro P Q
  obtain ⟨f,hfL,hfR,haux,hface,W,hSW,hW,hWv⟩ :=
    embed_ordinary_transformer_modes C hd l r next L R hLR hLe hRe S hL hR hs
  have hl (i : I) : l i ≠ l (next i) := fun h => (hLe i).ne (congrArg L h)
  have hr (i : I) : r i ≠ r (next i) := fun h => (hRe i).ne (congrArg R h)
  let K := edgeFamily l r next internalKinds
  let J := embeddedEdges f K
  have hbound : J.card ≤ 11*Fintype.card I := by
    calc
      _ ≤ K.card := card_image_le
      _ ≤ (internalKinds ×ˢ (univ : Finset I)).card := card_image_le
      _ = _ := by rw [card_product,card_univ]; rfl
  have hleft : embeddedEdges f (edgeFamily l r next {.leftRoot}) = P := by
    ext e
    simp [P,embeddedEdges,edgeFamily,DLP.Published.Lee.Transformer.edge,hfL]
  have hright : embeddedEdges f (edgeFamily l r next {.rightRoot}) = Q := by
    ext e
    simp [Q,embeddedEdges,edgeFamily,DLP.Published.Lee.Transformer.edge,hfR]
  have hsplit (k : EdgeKind) :
      edgeFamily l r next (insert k internalKinds) =
        K ∪ edgeFamily l r next {k} := by
    ext e
    simp only [K,edgeFamily,mem_image,Prod.exists,mem_product,mem_insert,mem_univ,
      and_true,mem_union,mem_singleton]
    grind
  have havoid (e : Sym2 V) (he : e ∈ J) : ∃ v ∈ e, v ∉ S := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨⟨k,i⟩,hk,rfl⟩ := mem_image.mp hd
    have hmem := (mem_product.mp hk).1
    cases k <;> simp_all only [internalKinds,mem_insert,mem_singleton,reduceCtorEq,or_false,false_or]
    all_goals first
      | (refine ⟨f (.x i),?_,(haux i).1⟩; simp [DLP.Published.Lee.Transformer.edge]; done)
      | (refine ⟨f (.x (next i)),?_,(haux (next i)).1⟩;
          simp [DLP.Published.Lee.Transformer.edge]; done)
      | (refine ⟨f (.y i),?_,(haux i).2.1⟩; simp [DLP.Published.Lee.Transformer.edge]; done)
      | (refine ⟨f (.z i),?_,(haux i).2.2⟩; simp [DLP.Published.Lee.Transformer.edge]; done)
  have heP (e : Sym2 V) (he : e ∈ P) (v : V) (hv : v ∈ e) : v ∈ S := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ hL _) (fun h => h.symm ▸ hL _)
  have heQ (e : Sym2 V) (he : e ∈ Q) (v : V) (hv : v ∈ e) : v ∈ S := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ hR _) (fun h => h.symm ▸ hR _)
  have hmode (m : Bool) := decomposition_embedding f
    (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
    (mode_disjoint l r next hl hr hLi hRi m) (mode_cover l r next hl hr m)
    (fun T hT => (TypedEncoding.isAllowed_iff (ordinaryComplex C) _).mpr (hface m T hT))
  have hmode' (m : Bool) :
      IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
        (J ∪ if m then Q else P) ((modes l r next m).image (fun T => T.map f)) := by
    have h := hmode m
    have hunion (U : Finset (Sym2 (Vertex A B I))) :
        embeddedEdges f (K ∪ U) = J ∪ embeddedEdges f U := by
      simp only [J,embeddedEdges,image_union]
    rw [hsplit,hunion] at h
    cases m
    · simpa only [selectedRoot,Bool.false_eq_true,ite_false,hleft] using h
    · simpa only [selectedRoot,ite_true,hright] using h
  refine ⟨J,hbound,⟨?_,?_,⟨_,hmode' false⟩,⟨_,hmode' true⟩⟩,W,hSW,hW,?_,havoid,?_⟩
  · exact disjoint_left.mpr (fun e hJ hP => (havoid e hJ).elim
      (fun v ⟨hv,hn⟩ => hn (heP e hP v hv)))
  · exact disjoint_left.mpr (fun e hJ hQ => (havoid e hJ).elim
      (fun v ⟨hv,hn⟩ => hn (heQ e hQ v hv)))
  · intro e he v hv
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    induction d using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk,Sym2.mem_iff] at hv
      exact hv.elim (fun h => h.symm ▸ hWv a) (fun h => h.symm ▸ hWv b)
  · intro e he v hv hS'
    have hroot (a : Vertex A B I) (ha : f a = v) : (∃ a, v = L a) ∨ ∃ b, v = R b := by
      cases a with
      | left a => exact Or.inl ⟨a,ha.symm.trans (hfL a)⟩
      | right b => exact Or.inr ⟨b,ha.symm.trans (hfR b)⟩
      | x i => exact ((haux i).1 (ha.symm ▸ hS')).elim
      | y i => exact ((haux i).2.1 (ha.symm ▸ hS')).elim
      | z i => exact ((haux i).2.2 (ha.symm ▸ hS')).elim
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    induction d using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk,Sym2.mem_iff] at hv
      exact hv.elim (fun h => hroot a h.symm) (fun h => hroot b h.symm)

theorem ordinary_cycle_transformer (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (hLe : ∀ i, C.graph.Adj (L (l i)) (L (l (next i))))
    (hRe : ∀ i, C.graph.Adj (R (r i)) (R (r (next i))))
    (hLi : Function.Injective (fun i => s(l i,l (next i))))
    (hRi : Function.Injective (fun i => s(r i,r (next i))))
    (S : Finset V) (hL : ∀ a, L a ∈ S) (hR : ∀ b, R b ∈ S)
    (hs : (S.card : ℝ)+3*Fintype.card I ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset I).image (fun i => s(L (l i),L (l (next i))))
    let Q := (univ : Finset I).image (fun i => s(R (r i),R (r (next i))))
    ∃ J : Finset (Sym2 V), J.card ≤ 11*Fintype.card I ∧
      IsTransformer (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) J P Q ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+3*Fintype.card I ∧
        (∀ e ∈ J, ∀ v ∈ e, v ∈ W) ∧ ∀ e ∈ J, ∃ v ∈ e, v ∉ S := by
  obtain ⟨J,hJ,ht,W,hSW,hW,hWv,hnew,_⟩ := ordinary_cycle_transformer_support C hd l r next L R hLR
    hLe hRe hLi hRi S hL hR hs
  exact ⟨J,hJ,ht,W,hSW,hW,hWv,hnew⟩

end
end DLP.Round11

#print axioms DLP.Round11.embed_ordinary_transformer_modes
#print axioms DLP.Round11.ordinary_cycle_transformer
#print axioms DLP.Round11.ordinary_cycle_transformer_support
