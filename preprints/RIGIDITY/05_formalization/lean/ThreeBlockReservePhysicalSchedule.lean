import ThreeBlockReserveTrace
import ThreeBlockReserveClonePools

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- Unordered root pair of a wedge in the replacement table. -/
def reserveRowPair (t : Fin 3 → V) (i : Fin 3) : Sym2 V :=
  s(t (reserveWedgeRoots i 0), t (reserveWedgeRoots i 1))

def reserveMissingMask (H : Host V I) (t : Fin 3 → V) (i : Fin 3) : Bool :=
  decide (¬ H.G.Adj (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1)))

omit [Fintype V] in
theorem reserve_image_three (f : Fin 3 → V) :
    univ.image f = {f 0,f 1,f 2} := by
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  simp

private theorem physical_path_length {k : ℕ} {path : List V} (h : path ∈ reserve_draw_paths k) :
    path.length = k := by
  induction k generalizing path with
  | zero => simpa [reserve_draw_paths] using h
  | succ k ih =>
    obtain ⟨⟨a,rest⟩, hp, rfl⟩ := mem_image.mp (by simpa only [reserve_draw_paths] using h)
    rw [List.length_cons, ih (mem_product.mp hp).2]

private theorem wedge_index₀ :
    ∀ i, reserveWedgeSlots i 0 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 0) : Fin 3 ⊕ Fin 12) := by decide
private theorem wedge_index₁ :
    ∀ i, reserveWedgeSlots i 1 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 1) : Fin 3 ⊕ Fin 12) := by decide
private theorem wedge_index₂ :
    ∀ i, reserveWedgeSlots i 2 =
      finSumFinEquiv (.inr (reserveWedgeDraw i) : Fin 3 ⊕ Fin 12) := by decide
private theorem repair_index₀ :
    ∀ i, reserveRepairSlots i 0 =
      finSumFinEquiv (.inr (reserveCanonicalPosition i) : Fin 3 ⊕ Fin 12) := by decide
private theorem repair_index₁ :
    ∀ i, reserveRepairSlots i 1 =
      finSumFinEquiv (.inr (reserveRepairFirstDraw i) : Fin 3 ⊕ Fin 12) := by decide
private theorem repair_index₂ :
    ∀ i, reserveRepairSlots i 2 =
      finSumFinEquiv (.inr (reserveRepairSecondDraw i) : Fin 3 ⊕ Fin 12) := by decide

/-- Clone supply realizes every row of the signed replacement table by
twelve finite draws. The canonical pool is the same for a given
unordered pair in every row containing that pair. -/
theorem reserve_physical_row_schedule (H : Host V I) (F : Set (Multiset I)) {m : ℕ}
    (hSupply : ReserveCloneSupply H F m) (t : Fin 3 → V)
    (hType : ({H.lab (t 0),H.lab (t 1),H.lab (t 2)} : Multiset I) ∈ F) :
    ∃ pool : List V → Finset V,
      (∀ h, m ≤ (pool h).card) ∧
      (∀ i h, h.length = (reserveCanonicalPosition i).val →
        pool h = reserveCanonicalPool H F (reserveRowPair t i)) ∧
      ∀ p ∈ reserve_draw_paths 12, reserve_joint_weight (reserve_uniform_draw pool) [] p ≠ 0 →
        ∀ j, reserveReplacementSign (reserveMissingMask H t) j ≠ 0 →
          IsAllowed H F (univ.image (reservePathSlots t p ∘ reserveReplacementSlots j)) := by
  obtain ⟨X,Y,Z,hX,hY,hZ,hOcta⟩ := reserve_octahedral_clone_pools hSupply hType
  let O : ReserveOctaPools V := ⟨X,Y,Z⟩
  let C (i : Fin 3) := reserveCanonicalPool H F (reserveRowPair t i)
  let u (i : Fin 3) := t (reserveWedgeRoots i 0)
  let v (i : Fin 3) := t (reserveWedgeRoots i 1)
  have hC (i : Fin 3) : m ≤ (C i).card := by
    obtain ⟨p01,p02,p12⟩ := SupportsPair.of_triple hType
    apply reserve_canonical_pool_card hSupply (u i) (v i)
    fin_cases i <;> first | exact p01 | exact p02 | exact p12
  let wedge (i : Fin 3) (b : V) :=
    H.G.Adj (u i) b ∧ H.G.Adj (v i) b ∧
      ({H.lab (u i),H.lab (v i),H.lab b} : Multiset I) ∈ F
  have hWedge (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y x)
      (z : V) (hz : z ∈ Z x y) (i : Fin 3) : wedge i (![z,y,x] i) := by
    obtain ⟨hxl,hyl,hzl,h0z,h1z,h0y,h2y,h1x,h2x,_⟩ := hOcta x hx y hy z hz
    have hs : ({H.lab (t 0),H.lab (t 2),H.lab (t 1)} : Multiset I) ∈ F := by
      have he : ({H.lab (t 0),H.lab (t 1),H.lab (t 2)} : Multiset I) =
          {H.lab (t 0),H.lab (t 2),H.lab (t 1)} := congrArg (Multiset.cons (H.lab (t 0)))
            (Multiset.cons_swap (H.lab (t 1)) (H.lab (t 2)) 0)
      rwa [← he]
    have hr : ({H.lab (t 1),H.lab (t 2),H.lab (t 0)} : Multiset I) ∈ F := by
      have he : ({H.lab (t 0),H.lab (t 1),H.lab (t 2)} : Multiset I) =
          {H.lab (t 1),H.lab (t 2),H.lab (t 0)} :=
        (Multiset.cons_swap (H.lab (t 0)) (H.lab (t 1)) {H.lab (t 2)}).trans
          (congrArg (Multiset.cons (H.lab (t 1))) (Multiset.cons_swap (H.lab (t 0)) (H.lab (t 2)) 0))
      rwa [← he]
    fin_cases i
    · exact ⟨h0z,h1z,by
        change ({H.lab (t 0),H.lab (t 1),H.lab z} : Multiset I) ∈ F
        simpa only [hzl] using hType⟩
    · exact ⟨h0y,h2y,by
        change ({H.lab (t 0),H.lab (t 2),H.lab y} : Multiset I) ∈ F
        simpa only [hyl] using hs⟩
    · exact ⟨h1x,h2x,by
        change ({H.lab (t 1),H.lab (t 2),H.lab x} : Multiset I) ∈ F
        simpa only [hxl] using hr⟩
  let repair (i : Fin 3) (b c : V) (Q : Finset V × (V → Finset V)) :=
    m ≤ Q.1.card ∧ (∀ x ∈ Q.1, m ≤ (Q.2 x).card) ∧
      ∀ x ∈ Q.1, ∀ y ∈ Q.2 x,
        IsAllowed H F {u i,y,b} ∧ IsAllowed H F {x,v i,b} ∧ IsAllowed H F {x,y,c} ∧
        IsAllowed H F {u i,y,c} ∧ IsAllowed H F {x,v i,c} ∧ IsAllowed H F {x,y,b}
  have hRepair (i : Fin 3) (b c : V) (h : wedge i b ∧ c ∈ C i) :
      ∃ Q, repair i b c Q := by
    have hcan : reserveCanonicalCandidate H F s(u i,v i) c := (mem_filter.mp h.2).2
    obtain ⟨A,B,hA,hB,hOk⟩ := reserve_canonical_repair_pools hSupply h.1.1 h.1.2.1 h.1.2.2 hcan
    exact ⟨(A,B),hA,hB,hOk⟩
  let R (i : Fin 3) (b c : V) :=
    if h : wedge i b ∧ c ∈ C i then (hRepair i b c h).choose else (univ, fun _ => univ)
  have hR (i : Fin 3) (b c : V) (h : wedge i b ∧ c ∈ C i) : repair i b c (R i b c) := by
    simpa only [R, dite_eq_left h] using (hRepair i b c h).choose_spec
  let pool := reserveTwelvePool m (t 0) O C R
  refine ⟨pool, reserve_twelve_pool_card (hX.trans (card_le_univ X)) _ _ _ _ hC, ?_, ?_⟩
  · exact fun i h hh => reserve_twelve_canonical_pool m (t 0) O C R i h hh
  · intro p hp hMass j hj
    let a (k : ℕ) := p[k]?.getD (t 0)
    let vtx := reservePathSlots t p
    have hTrace := reserve_twelve_path_mem (t 0) O C R hX hY hZ
      (fun x hx y hy z hz i c hc => (hR i _ c ⟨hWedge x hx y hy z hz i,hc⟩).1)
      (fun x hx y hy z hz i c hc => (hR i _ c ⟨hWedge x hx y hy z hz i,hc⟩).2.1)
      p (physical_path_length hp) hMass
    obtain ⟨hx,hy,hz,hRest⟩ := hTrace
    have hReadRoot (i : Fin 3) :
        vtx (finSumFinEquiv (.inl i : Fin 3 ⊕ Fin 12)) = t i := by
      simp [vtx,reservePathSlots,reserveSlotRead]
    have hReadDraw (i : Fin 12) :
        vtx (finSumFinEquiv (.inr i : Fin 3 ⊕ Fin 12)) = a i.val := by
      simp [vtx,reservePathSlots,reserveSlotRead,a]
    have r₀ : vtx 0 = t 0 := hReadRoot 0
    have r₁ : vtx 1 = t 1 := hReadRoot 1
    have r₂ : vtx 2 = t 2 := hReadRoot 2
    have d₀ : vtx 3 = a 0 := hReadDraw 0
    have d₁ : vtx 4 = a 1 := hReadDraw 1
    have d₂ : vtx 5 = a 2 := hReadDraw 2
    have w₀ (i : Fin 3) : vtx (reserveWedgeSlots i 0) = u i := by rw [wedge_index₀, hReadRoot]
    have w₁ (i : Fin 3) : vtx (reserveWedgeSlots i 1) = v i := by rw [wedge_index₁, hReadRoot]
    have w₂ (i : Fin 3) : vtx (reserveWedgeSlots i 2) = a (reserveWedgeDraw i).val := by
      rw [wedge_index₂, hReadDraw]
    have c₀ (i : Fin 3) : vtx (reserveRepairSlots i 0) = a (reserveCanonicalPosition i).val := by
      rw [repair_index₀, hReadDraw]
    have c₁ (i : Fin 3) : vtx (reserveRepairSlots i 1) = a (reserveRepairFirstDraw i).val := by
      rw [repair_index₁, hReadDraw]
    have c₂ (i : Fin 3) : vtx (reserveRepairSlots i 2) = a (reserveRepairSecondDraw i).val := by
      rw [repair_index₂, hReadDraw]
    have hw (i : Fin 3) : wedge i (a (reserveWedgeDraw i).val) := by
      have h := hWedge (a 0) hx (a 1) hy (a 2) hz i
      have he : ![a 2,a 1,a 0] i = a (reserveWedgeDraw i).val := by fin_cases i <;> rfl
      rwa [he] at h
    rw [reserve_image_three]
    rcases j with j | i | ⟨i,j⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,h3,h4⟩ := hOcta (a 0) hx (a 1) hy (a 2) hz
      fin_cases j
      · change IsAllowed H F {vtx 3,vtx 4,vtx 5}
        rwa [d₀,d₁,d₂]
      · change IsAllowed H F {vtx 0,vtx 4,vtx 5}
        rwa [r₀,d₁,d₂]
      · change IsAllowed H F {vtx 3,vtx 1,vtx 5}
        rwa [d₀,r₁,d₂]
      · change IsAllowed H F {vtx 3,vtx 4,vtx 2}
        rwa [d₀,d₁,r₂]
    · have hAdj : H.G.Adj (u i) (v i) := by
        by_contra h
        exact hj (by simp [reserveReplacementSign,reserveMissingMask,u,v,h])
      have h := hw i
      change IsAllowed H F {vtx (reserveWedgeSlots i 0),vtx (reserveWedgeSlots i 1),
        vtx (reserveWedgeSlots i 2)}
      rw [w₀,w₁,w₂]
      exact reserve_labelled_triple hAdj h.1 h.2.1 h.2.2
    · obtain ⟨hc,ha,hb⟩ := hRest i
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (hR i _ _ ⟨hw i,hc⟩).2.2 _ ha _ hb
      change IsAllowed H F
        {vtx (reserveReplacementSlots (.inr (.inr (i,j))) 0),
          vtx (reserveReplacementSlots (.inr (.inr (i,j))) 1),
          vtx (reserveReplacementSlots (.inr (.inr (i,j))) 2)}
      fin_cases j
      · simpa [reserveReplacementSlots, w₀, w₂, c₂] using h1
      · simpa [reserveReplacementSlots, w₁, w₂, c₁] using h2
      · simpa [reserveReplacementSlots, c₀, c₁, c₂] using h3
      · simpa [reserveReplacementSlots, w₀, c₀, c₂] using h4
      · simpa [reserveReplacementSlots, w₁, c₀, c₁] using h5
      · simpa [reserveReplacementSlots, w₂, c₁, c₂] using h6

#print axioms reserve_physical_row_schedule

end

end DLP.PaperC
