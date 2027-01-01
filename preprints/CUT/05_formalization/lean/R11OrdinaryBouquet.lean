module

public import R11OrdinaryTransformer
public import R11TwelveCycleTemplate

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type} [Fintype V]

set_option maxHeartbeats 900000 in
/-- Embed the decomposable nine-vertex terminal of the twelve-cycle
transformer outside the entire previously occupied set. -/
theorem embed_ordinary_bouquet (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (u : V) (S : Finset V)
    (hs : (S.card : ℝ)+9 ≤ (1-4*d₁)*C.order) :
    ∃ R : Fin 9 ↪ V, (∀ j, R j ∉ S) ∧
      (∀ i : Fin 4, C.graph.IsNClique 3 ((bouquetTriangle i).map R)) ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+9 ∧ ∀ j, R j ∈ W := by
  obtain ⟨hub,hHub,_,_,_,_⟩ := Round15.fresh_cone_apex C hd S (by linarith) u u u u
  let S₁ := insert hub S
  have hS₁ : S₁.card ≤ S.card+1 := card_insert_le _ _
  have hS₁' : (S₁.card : ℝ) ≤ S.card+1 := by exact_mod_cast hS₁
  obtain ⟨X,hX,hXa⟩ := embed_ordinary_four_layer C hd S₁
    (fun _ : Fin 4 => hub) (fun _ => hub) (fun _ => hub) (fun _ => hub)
    (by simp only [Fintype.card_fin,Nat.cast_ofNat]; linarith)
  let S₂ := S₁ ∪ univ.map X
  have hS₂ : S₂.card ≤ S.card+5 := by
    have hh : S₂.card ≤ S₁.card+4 := by simpa [S₂] using card_union_le S₁ (univ.map X)
    omega
  have hS₂' : (S₂.card : ℝ) ≤ S.card+5 := by exact_mod_cast hS₂
  obtain ⟨Y,hY,hYa⟩ := embed_ordinary_four_layer C hd S₂
    (fun _ : Fin 4 => hub) X X X (by simp only [Fintype.card_fin,Nat.cast_ofNat]; linarith)
  let idx (j : Fin 9) : Fin 4 := ⟨(j.val-1)/2,by have := j.isLt; omega⟩
  let f (j : Fin 9) : V :=
    if j.val = 0 then hub else if j.val % 2 = 1 then X (idx j) else Y (idx j)
  have hX0 (i : Fin 4) : X i ≠ hub := fun h => hX i (h.symm ▸ mem_insert_self _ _)
  have hY0 (i : Fin 4) : Y i ≠ hub :=
    fun h => hY i (mem_union_left _ (h.symm ▸ mem_insert_self _ _))
  have hXY (i j : Fin 4) : X i ≠ Y j :=
    fun h => hY j (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,h⟩))
  have hf : Function.Injective f := by
    intro i j eq
    unfold f at eq
    split_ifs at eq with hi hj hpi hpj
    all_goals first
      | exact (hX0 _ eq).elim
      | exact (hX0 _ eq.symm).elim
      | exact (hY0 _ eq).elim
      | exact (hY0 _ eq.symm).elim
      | exact (hXY _ _ eq).elim
      | exact (hXY _ _ eq.symm).elim
      | (apply Fin.ext; have h := congrArg Fin.val (X.injective eq); change (i.val-1)/2 = (j.val-1)/2 at h; omega)
      | (apply Fin.ext; have h := congrArg Fin.val (Y.injective eq); change (i.val-1)/2 = (j.val-1)/2 at h; omega)
      | (apply Fin.ext; omega)
  let R : Fin 9 ↪ V := ⟨f,hf⟩
  let W := S₂ ∪ univ.map Y
  refine ⟨R,?_,?_,W,?_,?_,?_⟩
  · intro j
    change f j ∉ S
    unfold f
    split_ifs
    exact hHub
    exact fun h => hX _ (mem_insert_of_mem h)
    exact fun h => hY _ (mem_union_left _ (mem_insert_of_mem h))
  · intro i
    have h0 : R 0 = hub := by simp [R,f]
    have hx : R ⟨2*i.val+1,by omega⟩ = X i := by
      change f ⟨2*i.val+1,by omega⟩ = X i
      have hz : 2*i.val+1 ≠ 0 := by omega
      have ho : (2*i.val+1)%2 = 1 := by omega
      simp only [f,hz,ho,ite_false,ite_true,idx]
      apply congrArg X
      apply Fin.ext
      change (2*i.val+1-1)/2 = i.val
      omega
    have hy : R ⟨2*i.val+2,by omega⟩ = Y i := by
      change f ⟨2*i.val+2,by omega⟩ = Y i
      have hz : 2*i.val+2 ≠ 0 := by omega
      have ho : (2*i.val+2)%2 ≠ 1 := by omega
      simp only [f,hz,ho,ite_false,idx]
      apply congrArg Y
      apply Fin.ext
      change (2*i.val+2-1)/2 = i.val
      omega
    simp only [bouquetTriangle,map_insert,map_singleton,h0,hx,hy]
    exact is3Clique_triple_iff.mpr ⟨(hXa i).1,(hYa i).1,(hYa i).2.1⟩
  · exact (subset_insert _ _).trans (subset_union_left.trans subset_union_left)
  · have hh : W.card ≤ S₂.card+4 := by simpa [W] using card_union_le S₂ (univ.map Y)
    omega
  · intro j
    change f j ∈ W
    unfold f
    split_ifs
    exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
    exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨_,mem_univ _,rfl⟩))
    exact mem_union_right _ (mem_map.mpr ⟨_,mem_univ _,rfl⟩)

end
end DLP.Round11

#print axioms DLP.Round11.embed_ordinary_bouquet
