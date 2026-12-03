import ThreeBlockReserveDistinguishedHost
import ThreeBlockReserveGroupTypical
import ThreeBlockReserveInitialWeights

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

namespace ReserveGroupLedger

variable {V C L : Type} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}
variable (G : ReserveGroupLedger cell pairs L)

/-- The two-root query for the selected reserve labels counts each
allowed completing vertex once. -/
theorem reserved_completion_count (A : G.Assignments) (pick : Sym2 C → Option L) (fallback : L)
    (F : Set (Multiset C)) (density : C → C → ℝ) (ζ : ℝ)
    (hPick : ∀ r z, SupportsPair F (cell r) z →
      ∃ l, pick s(cell r,z) = some l ∧ G.CellQuery z {r} (fun _ => l) ∧
        G.baseOn (cell r) z l = density (cell r) z)
    (hTypical : ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
      |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
        ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
          ζ*(reserveCellVertices cell z).card)
    {u v : V} {z : C} (hadj : (G.reservedHost A pick).G.Adj u v)
    (hF : ({cell u,cell v,z} : Multiset C) ∈ F) :
    |(((univ : Finset V).filter (fun w =>
        IsAllowed (G.reservedHost A pick) F {u,v,w} ∧ cell w = z)).card : ℝ) -
      ((reserveCellVertices cell z).card : ℝ)*density (cell u) z*density (cell v) z| ≤
        ζ*(reserveCellVertices cell z).card := by
  let H := G.reservedHost A pick
  let kind (r : V) := (pick s(cell r,z)).getD fallback
  have hAt (r : V) (hr : SupportsPair F (cell r) z) :
      pick s(cell r,z) = some (kind r) ∧ G.CellQuery z {r} (fun _ => kind r) ∧
        G.baseOn (cell r) z (kind r) = density (cell r) z := by
    obtain ⟨l,hl,hSingle,hd⟩ := hPick r z hr
    simp only [kind,hl,Option.getD_some]
    exact ⟨True.intro,hSingle,hd⟩
  obtain ⟨_,hu,hv⟩ := SupportsPair.of_triple hF
  have hu' := hAt u hu
  have hv' := hAt v hv
  have hQuery : G.CellQuery z {u,v} kind := by
    intro r h
    rcases (show r = u ∨ r = v from by simpa only [mem_insert,mem_singleton] using h) with rfl | rfl
    · exact hu'.2.1 _ (mem_singleton_self _)
    · exact hv'.2.1 _ (mem_singleton_self _)
  have hCard : ({u,v} : Finset V).card ≤ 8 := by simp [hadj.ne]
  have h := hTypical z {u,v} kind hCard hQuery
  have hSet : reserveQueryMatches cell (G.assembled A) z {u,v} kind =
      (univ : Finset V).filter (fun w => IsAllowed H F {u,v,w} ∧ cell w = z) := by
    ext w
    simp only [reserveQueryMatches,reserveCellVertices,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hw,hEdges⟩
      have hau := (G.reserved_adj A pick (u := u) (v := w) (by rw [hw]; exact hu'.1)).mpr
        (hEdges u (by simp))
      have hav := (G.reserved_adj A pick (u := v) (v := w) (by rw [hw]; exact hv'.1)).mpr
        (hEdges v (by simp))
      exact ⟨reserve_labelled_triple hadj hau hav (by simpa [H,reservedHost,hw] using hF),hw⟩
    · rintro ⟨hAllowed,hw⟩
      obtain ⟨_,hua,hva,_⟩ := reserve_allowed_data hAllowed
      refine ⟨hw,?_⟩
      intro r hr
      rcases (show r = u ∨ r = v from by simpa only [mem_insert,mem_singleton] using hr) with hru | hrv
      · rw [hru]
        exact (G.reserved_adj A pick (u := u) (v := w) (by rw [hw]; exact hu'.1)).mp hua
      · rw [hrv]
        exact (G.reserved_adj A pick (u := v) (v := w) (by rw [hw]; exact hv'.1)).mp hva
  rw [hSet,prod_insert (by simpa using hadj.ne),prod_singleton,hu'.2.2,hv'.2.2] at h
  simpa only [H,mul_assoc] using h

set_option maxHeartbeats 1000000 in
/-- The typicality assertion of the constructed graph supplies the
full unordered starting-load bound. -/
theorem reserved_starting_weights (A : G.Assignments) (pick : Sym2 C → Option L) (fallback : L)
    (F : Set (Multiset C)) (density : C → C → ℝ) (mass : C → C → C → ℝ)
    {n η γ θ ζ : ℝ} (hn : 0 < n) (hη : 0 < η) (hγ : 0 < γ) (hθ : 0 < θ) (hζ : 0 ≤ ζ)
    (hSize : ∀ x, η*n ≤ ((reserveCellVertices cell x).card : ℝ) ∧
      ((reserveCellVertices cell x).card : ℝ) ≤ n)
    (hDensity : ∀ x y, SupportsPair F x y → γ ≤ density x y ∧ density x y ≤ 1)
    (hSym : ∀ x y, density y x = density x y)
    (hSwap : ∀ x y z, mass y x z = mass x y z)
    (hRotate : ∀ x y z, mass y z x = mass x y z)
    (hMass : ∀ x y z, ({x,y,z} : Multiset C) ∈ F → θ*n^2 ≤ mass x y z ∧ mass x y z ≤ n^2)
    (hPickedSupport : ∀ x y l, pick s(x,y) = some l → SupportsPair F x y)
    (hTotal : ∀ x y, SupportsPair F x y →
      ∑ z ∈ (univ.filter (fun z => ({x,y,z} : Multiset C) ∈ F)), mass x y z =
        ((reserveCellVertices cell x).card : ℝ)*((reserveCellVertices cell y).card : ℝ)*density x y)
    (hPick : ∀ r z, SupportsPair F (cell r) z →
      ∃ l, pick s(cell r,z) = some l ∧ G.CellQuery z {r} (fun _ => l) ∧
        G.baseOn (cell r) z l = density (cell r) z)
    (hTypical : ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
      |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
        ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
          ζ*(reserveCellVertices cell z).card) :
    let H := G.reservedHost A pick
    ∃ w : Finset V → ℝ,
      (∀ T, IsAllowed H F T → θ/n ≤ w T ∧ w T ≤ (1/(η^3*γ^3))/n) ∧
      ∀ e ∈ H.G.edgeSet,
        |(∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T)-1| ≤ ζ/γ^2 := by
  let H := G.reservedHost A pick
  let size : C → ℝ := fun x => (reserveCellVertices cell x).card
  have hPresent (u v : V) (he : H.G.Adj u v) : SupportsPair F (H.lab u) (H.lab v) := by
    obtain ⟨l,hl,_⟩ := he
    exact hPickedSupport _ _ l hl
  have hCounts (u v : V) (z : C) (hadj : H.G.Adj u v)
      (hF : ({H.lab u,H.lab v,z} : Multiset C) ∈ F) :
      |(((univ : Finset V).filter (fun w => IsAllowed H F {u,v,w} ∧ H.lab w = z)).card : ℝ) -
        size z*density (H.lab u) z*density (H.lab v) z| ≤ ζ*size z := by
    exact G.reserved_completion_count A pick fallback F density ζ hPick hTypical hadj hF
  refine reserve_starting_weights_of_typical H F size density mass hn hη hγ hθ hζ
    hSize hDensity hSym hSwap hRotate hMass hPresent hTotal ?_
  intro u v z hadj hF
  simpa only [reserve_filter_classical] using hCounts u v z hadj hF

end ReserveGroupLedger

#print axioms ReserveGroupLedger.reserved_completion_count
#print axioms ReserveGroupLedger.reserved_starting_weights

end

end DLP.PaperC
