import ThreeBlockReserveGroupClones
import ThreeBlockReserveCloneScale
import ThreeBlockReserveCompletionCounts
import ThreeBlockScaleCompletion

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

private def reserveSigmaFibreEquiv {C : Type} (X : C → Type) (x : C) :
    ReserveFibre (Sigma.fst : (Sigma X) → C) x ≃ X x where
  toFun := fun a => a.2 ▸ a.1.2
  invFun := fun a => ⟨⟨x,a⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,u⟩,hi⟩
    dsimp at hi
    subst i
    rfl
  right_inv := by intro a; rfl

private theorem reserve_insert_classical {W : Type*} (x : W) (S : Finset W) (d : DecidableEq W) :
    @Insert.insert W (Finset W) (@Finset.instInsert W d) x S =
      @Insert.insert W (Finset W) (@Finset.instInsert W (fun a b => Classical.propDecidable (a = b))) x S := by
  ext y
  simp only [mem_insert]

set_option maxHeartbeats 1000000 in
/-- Complete the distinguished-label reserve of a scale. The
constructed reserve supplies geometry and a starting load; its
physical lattice witness is the input from the bulk records. -/
theorem reserve_complete_typical_scale {C L : Type} [Fintype C] [LinearOrder C]
    (F : Set (Multiset C)) (fallback : L) {η γ θ : ℝ}
    (hη : 0 < η ∧ η ≤ 1) (hγ : 0 < γ ∧ γ ≤ 1) (hθ : 0 < θ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      ∀ (X : C → Type) [∀ x, Fintype (X x)] [∀ x, Nonempty (X x)]
      {pairs : Finset (C × C)}
      (G : ReserveGroupLedger (Sigma.fst : (Sigma X) → C) pairs L)
      (A : G.Assignments) (pick : Sym2 C → Option L)
      (K : Host (Sigma X) C) (P : C → C → C → Bool)
      (density : C → C → ℝ) (mass : C → C → C → ℝ),
      let H := G.reservedHost A pick
      let n := Fintype.card (Sigma X)
      let size : C → ℝ := fun x => (reserveCellVertices Sigma.fst x : Finset (Sigma X)).card
      0 < n → N ≤ n →
      (∀ x, η*n ≤ (Fintype.card (X x) : ℝ)) →
      (∀ a b c, P b a c = P a b c) → (∀ a b c, P a c b = P a b c) →
      (∀ a b c (u : X a) (v : X b) (w : X c), IsAllowed K F {⟨a,u⟩,⟨b,v⟩,⟨c,w⟩} ↔ P a b c) →
      H.G ≤ K.G → H.lab = K.lab → IsPhysical K F (edges H) →
      (∀ x y, SupportsPair F x y → γ ≤ density x y ∧ density x y ≤ 1) →
      (∀ x y, density y x = density x y) →
      (∀ x y z, mass y x z = mass x y z) →
      (∀ x y z, mass y z x = mass x y z) →
      (∀ x y z, ({x,y,z} : Multiset C) ∈ F → θ*(n : ℝ)^2 ≤ mass x y z ∧ mass x y z ≤ (n : ℝ)^2) →
      (∀ x y l, pick s(x,y) = some l → SupportsPair F x y) →
      (∀ x y, SupportsPair F x y →
        ∑ z ∈ (univ.filter (fun z => ({x,y,z} : Multiset C) ∈ F)), mass x y z = size x*size y*density x y) →
      (∀ (r : Sigma X) z, SupportsPair F r.1 z →
        ∃ l, pick s(r.1,z) = some l ∧ G.CellQuery z {r} (fun _ => l) ∧
          G.baseOn r.1 z l = density r.1 z) →
      (∀ z (S : Finset (Sigma X)) (kind : Sigma X → L), S.card ≤ 8 → G.CellQuery z S kind →
        |((reserveQueryMatches Sigma.fst (G.assembled A) z S kind).card : ℝ) -
          size z * ∏ r ∈ S, G.baseOn r.1 z (kind r)| ≤ ζ*size z) →
      ∃ D, IsDecomposition H F (edges H) D := by
  let c := η*γ^4/8
  have hc : 0 < c := div_pos (mul_pos hη.1 (pow_pos hγ.1 _)) (by norm_num)
  have hc₁ : c ≤ 1 := by
    have h := pow_le_one₀ hγ.1.le hγ.2 (n := 4)
    have hh := mul_le_mul hη.2 h (pow_nonneg hγ.1.le _) zero_le_one
    dsimp [c]
    linarith only [hh]
  obtain ⟨ζ₀,N₀,hζ₀,hComplete⟩ := reserve_scale_exact_completion (I := C) F η γ θ c
    hη.1 hγ.1 hθ hc hc₁
  obtain ⟨N₁,hRound⟩ := reserve_choose_clone_scale hη.1 hγ.1
  let ζ := min ζ₀ (γ^4/2)
  have hζ : 0 < ζ := lt_min hζ₀ (div_pos (pow_pos hγ.1 _) (by norm_num))
  refine ⟨ζ,hζ,max N₀ N₁,?_⟩
  intro X _ _ pairs G A pick K P density mass H n size hn hN hCells hP₁ hP₂ hTemplate
    hSub hLab hPhysical hDensity hSym hSwap hRotate hMass hSupport hTotal hPick hTypical
  have hSize (x : C) : η*n ≤ size x ∧ size x ≤ n := by
    have he : (reserveCellVertices Sigma.fst x : Finset (Sigma X)).card = Fintype.card (X x) :=
      (reserve_cell_card x).trans (Fintype.card_congr (reserveSigmaFibreEquiv X x))
    have hCard : (reserveCellVertices (Sigma.fst : (Sigma X) → C) x).card ≤ n := card_le_univ _
    refine ⟨by simpa only [size,he] using hCells x,?_⟩
    change ((reserveCellVertices (Sigma.fst : (Sigma X) → C) x).card : ℝ) ≤ (n : ℝ)
    exact_mod_cast hCard
  obtain ⟨m,hm,hLinear,hRoom⟩ := hRound n ((le_max_right _ _).trans hN)
  have hClone : ReserveCloneSupply H F m :=
    G.reserved_clone_supply A pick fallback F m n (min_le_right _ _) hγ (fun x => (hSize x).1) hRoom
      (fun z r h => by
        obtain ⟨l,hl,hQuery,he⟩ := hPick r z h.symm
        exact ⟨l,hl,hQuery,he.symm ▸ (hDensity r.1 z h.symm).1⟩) hTypical
  obtain ⟨w,hW,hLoad⟩ := G.reserved_starting_weights A pick fallback F density mass
    (by exact_mod_cast hn) hη.1 hγ.1 hθ hζ.le
    hSize hDensity hSym hSwap hRotate hMass hSupport hTotal hPick hTypical
  refine hComplete X K H P m w hn ((le_max_left _ _).trans hN) hCells hP₁ hP₂ ?_
    hSub hLab hPhysical hClone hm hLinear hW ?_
  · intro a b c x y z
    simpa only [reserve_insert_classical] using hTemplate a b c x y z
  · intro e he
    simpa only [H,reserve_filter_classical] using (hLoad e he).trans
      (div_le_div_of_nonneg_right (min_le_left ζ₀ _) (sq_nonneg γ))

#print axioms reserve_complete_typical_scale

end

end DLP.PaperC
