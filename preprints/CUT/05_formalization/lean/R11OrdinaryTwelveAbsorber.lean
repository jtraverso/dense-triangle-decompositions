module

public import R11OrdinaryBouquet

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle Trades

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private def bouquetPrefix (n : ℕ) (hn : n ≤ 12) (i : Fin n) : Fin 9 :=
  bouquetTour (Fin.castLE hn i)

private def bouquetPrefixFaces (n : ℕ) : Finset (Finset (Fin 9)) :=
  (univ.filter (fun i : Fin 4 => i.val < n/3)).image bouquetTriangle

set_option maxRecDepth 8192 in
private theorem bouquet_prefix_cover {n : ℕ} (hn : n ≤ 12) (h : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) :
    (bouquetPrefixFaces n).biUnion triEdges =
      univ.image (fun i => s(bouquetPrefix n hn i,bouquetPrefix n hn (finRotate n i))) := by
  rw [bouquetPrefixFaces,image_biUnion]
  simp only [bouquet_triangle_edges]
  rcases h with rfl | rfl | rfl | rfl <;>
    rw [show hn = (by decide) from Subsingleton.elim _ _] <;> decide

set_option maxRecDepth 8192 in
private theorem bouquet_prefix_injective {n : ℕ} (hn : n ≤ 12) (h : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) :
    Function.Injective (fun i => s(bouquetPrefix n hn i,bouquetPrefix n hn (finRotate n i))) := by
  change ∀ i j : Fin n, s(bouquetPrefix n hn i,bouquetPrefix n hn (finRotate n i)) =
      s(bouquetPrefix n hn j,bouquetPrefix n hn (finRotate n j)) → i = j
  rcases h with rfl | rfl | rfl | rfl <;>
    rw [show hn = (by decide) from Subsingleton.elim _ _] <;> decide

private theorem short_cycle_edges_injective {n : ℕ} (h : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) :
    Function.Injective (fun i : Fin n => s(i,finRotate n i)) := by
  change ∀ i j : Fin n, s(i,finRotate n i) = s(j,finRotate n j) → i = j
  rcases h with rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 1700000 in
/-- Each simple cycle obtained by expanding a routed triangle has a
two-mode ordinary absorber. Every private edge has a fresh endpoint. -/
theorem ordinary_catalogue_cycle_absorber_support (C : Complex V) {d₁ : ℝ} {n : ℕ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hn : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) (L : Fin n ↪ V)
    (hL : ∀ i, C.graph.Adj (L i) (L (finRotate n i)))
    (S : Finset V) (hS : ∀ i, L i ∈ S)
    (hs : (S.card : ℝ)+45 ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset (Fin n)).image (fun i => s(L i,L (finRotate n i)))
    ∃ A : Finset (Sym2 V), A.card ≤ 12*n ∧
      IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) A P ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+45 ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ W) ∧ (∀ e ∈ A, ∃ v ∈ e, v ∉ S) ∧
        ∀ e ∈ A, ∀ v ∈ e, v ∈ S → ∃ i, v = L i := by
  intro P
  have hn₁ : 0 < n := by omega
  have hn₂ : n ≤ 12 := by omega
  let tour := bouquetPrefix n hn₂
  obtain ⟨R,hRf,hRT,W₀,hSW,hW₀,hRW⟩ :=
    embed_ordinary_bouquet C hd (L ⟨0,hn₁⟩) S (by linarith)
  let D := bouquetPrefixFaces n
  let Q₀ := (univ : Finset (Fin n)).image (fun i => s(tour i,tour (finRotate n i)))
  let Q := embeddedEdges R Q₀
  have hDdis : (D : Set (Finset (Fin 9))).PairwiseDisjoint triEdges := by
    intro T hT U hU hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    obtain ⟨j,_,rfl⟩ := mem_image.mp hU
    exact bouquet_triangle_disjoint i j (fun h => hne (congrArg bouquetTriangle h))
  have hDcover : D.biUnion triEdges = Q₀ := by
    exact bouquet_prefix_cover hn₂ hn
  have hQdec := decomposition_embedding R (TypedEncoding.host (ordinaryComplex C))
    (TypedEncoding.types (ordinaryComplex C)) hDdis hDcover (fun T hT => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hT
      exact (TypedEncoding.isAllowed_iff (ordinaryComplex C) _).mpr (mem_cliqueFinset_iff.mpr (hRT i)))
  have hQeq : Q = (univ : Finset (Fin n)).image
      (fun i => s(R (tour i),R (tour (finRotate n i)))) := by
    simp only [Q,Q₀,embeddedEdges,image_image]
    rfl
  have hRedge (i : Fin n) : C.graph.Adj (R (tour i)) (R (tour (finRotate n i))) := by
    let e := s(R (tour i),R (tour (finRotate n i)))
    have hQe : e ∈ Q := by rw [hQeq]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨T,hT,heT⟩ := hQdec.exists_mem hQe
    exact C.graph.mem_edgeSet.mp (mem_filter.mp (triEdges_subset_edges (hQdec.1 T hT) heT)).2
  have hW₀' : (W₀.card : ℝ) ≤ S.card+9 := by exact_mod_cast hW₀
  have hn₂' : (n : ℝ) ≤ 12 := by exact_mod_cast hn₂
  obtain ⟨J,hJ,ht,W,hWsub,hWc,hWv,hJnew,hJroot⟩ :=
    ordinary_cycle_transformer_support C hd (id : Fin n → Fin n) tour (finRotate n) L R
      (fun a b h => hRf b (h ▸ hS a)) hL hRedge (short_cycle_edges_injective hn)
      (bouquet_prefix_injective hn₂ hn)
      W₀ (fun i => hSW (hS i)) hRW (by rw [Fintype.card_fin]; linarith)
  rw [← hQeq] at ht
  have hQW (e : Sym2 V) (he : e ∈ Q) (v : V) (hv : v ∈ e) : v ∈ W := by
    rw [hQeq] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ hWsub (hRW _))
      (fun h => h.symm ▸ hWsub (hRW _))
  have hQout (e : Sym2 V) (he : e ∈ Q) (v : V) (hv : v ∈ e) : v ∉ S := by
    rw [hQeq] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ hRf _) (fun h => h.symm ▸ hRf _)
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro e he hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hQout _ hq (L i) (by simp) (hS i)
  obtain ⟨hJP,hJQ,⟨D₀,hD₀⟩,⟨D₁,hD₁⟩⟩ := ht
  refine ⟨J ∪ Q,?_,⟨disjoint_union_left.mpr ⟨hJP,hPQ.symm⟩,⟨D₁,hD₁⟩,?_⟩,
    W,hSW.trans hWsub,?_,?_,?_,?_⟩
  · have hQc : Q.card ≤ n := by
      rw [hQeq]
      exact card_image_le.trans (by simp)
    have hJc : J.card ≤ 11*n := by simpa using hJ
    exact (card_union_le J Q).trans (by omega)
  · rw [show J ∪ Q ∪ P = (J ∪ P) ∪ Q by ac_rfl]
    exact ⟨_,hD₀.union hQdec (disjoint_union_left.mpr ⟨hJQ,hPQ⟩)⟩
  · simp only [Fintype.card_fin] at hWc
    omega
  · intro e he v hv
    exact (mem_union.mp he).elim (fun h => hWv e h v hv) (fun h => hQW e h v hv)
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨v,hv,hn⟩ := hJnew e he
      exact ⟨v,hv,fun h => hn (hSW h)⟩
    · induction e using Sym2.ind with
      | _ u v => exact ⟨u,by simp,hQout _ he u (by simp)⟩
  · intro e he v hv hvS
    rcases mem_union.mp he with h | h
    · exact (hJroot e h v hv (hSW hvS)).elim id (fun ⟨b,hb⟩ => (hRf b (hb ▸ hvS)).elim)
    · exact (hQout e h v hv hvS).elim

theorem ordinary_catalogue_cycle_absorber (C : Complex V) {d₁ : ℝ} {n : ℕ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hn : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) (L : Fin n ↪ V)
    (hL : ∀ i, C.graph.Adj (L i) (L (finRotate n i)))
    (S : Finset V) (hS : ∀ i, L i ∈ S)
    (hs : (S.card : ℝ)+45 ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset (Fin n)).image (fun i => s(L i,L (finRotate n i)))
    ∃ A : Finset (Sym2 V), A.card ≤ 12*n ∧
      IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) A P ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+45 ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ W) ∧ ∀ e ∈ A, ∃ v ∈ e, v ∉ S := by
  obtain ⟨A,hA,habs,W,hW,hcard,hv,hfresh,_⟩ := ordinary_catalogue_cycle_absorber_support C hd hn L hL S hS hs
  exact ⟨A,hA,habs,W,hW,hcard,hv,hfresh⟩

/-- The twelve-cycle case used in the physical odd switch. -/
theorem ordinary_twelve_cycle_absorber (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (L : Fin 12 ↪ V) (hL : ∀ i, C.graph.Adj (L i) (L (finRotate 12 i)))
    (S : Finset V) (hS : ∀ i, L i ∈ S)
    (hs : (S.card : ℝ)+45 ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset (Fin 12)).image (fun i => s(L i,L (finRotate 12 i)))
    ∃ A : Finset (Sym2 V), A.card ≤ 144 ∧
      IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) A P ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+45 ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ W) ∧ ∀ e ∈ A, ∃ v ∈ e, v ∉ S :=
  ordinary_catalogue_cycle_absorber C hd (Or.inr (Or.inr (Or.inr rfl))) L hL S hS hs

end
end DLP.Round11

#print axioms DLP.Round11.ordinary_twelve_cycle_absorber
#print axioms DLP.Round11.ordinary_catalogue_cycle_absorber
#print axioms DLP.Round11.ordinary_catalogue_cycle_absorber_support
