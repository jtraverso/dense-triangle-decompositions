import ThreeBlockReserveMatrixSeed

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

private def reserveFaceOrder (T : Finset V) (hT : T.card = 3) : Fin 3 → V :=
  fun i => ((Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hT)).symm i : ↥T).val

omit [Fintype V] in
private theorem image_reserveFaceOrder (T : Finset V) (hT : T.card = 3) :
    univ.image (reserveFaceOrder T hT) = T := by
  let e : Fin 3 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hT)).symm
  change univ.image (fun i => (e i).val) = T
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (e i).property
  · intro ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    exact mem_image.mpr ⟨i,mem_univ i,congrArg Subtype.val hi⟩

/-- Choose exactly one order per full-host triangle to feed an unordered
lift into the physical schedule. Each coefficient keeps its bound. -/
theorem reserve_diffuseSeed_of_unordered_full_lift {G H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} {c C lower upper A : ℝ} (hLab : G.lab = H.lab)
    (hSupply : ReserveCloneSupply H F m) (hm : 0 < m) (hn : 0 < Fintype.card V)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hScale : c * Fintype.card V ≤ (m : ℝ))
    (w source : Finset V → ℝ)
    (hC : 1 ≤ C) (hLower : 2 / C ≤ lower) (hUpper : upper + lower / 2 ≤ C)
    (hA : 0 ≤ A) (hSlack : A * (150 * (1 / c)^3) ≤ (lower / 2) / Fintype.card V)
    (hStart : ∀ T, IsAllowed H F T →
      lower / Fintype.card V ≤ w T ∧ w T ≤ upper / Fintype.card V)
    (hBound : ∀ T, IsAllowed G F T → |source T| ≤ A)
    (hLoad : ∀ e, (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), source T) =
      if e ∈ H.G.edgeSet then
        1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0) :
    ∃ ψ, IsDiffuseSeed H F C ψ := by
  let order (T : ↥(allowed G F)) := reserveFaceOrder T.val (mem_filter.mp T.property).2.1
  have hOrder (T : ↥(allowed G F)) : univ.image (order T) = T.val :=
    image_reserveFaceOrder T.val _
  let full := (allowed G F).attach.image order
  have hFull (t : Fin 3 → V) (ht : t ∈ full) : IsAllowed G F (univ.image t) := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    rw [hOrder]
    exact (mem_filter.mp T.property).2
  let g (t : Fin 3 → V) := source (univ.image t)
  have hExact (e : Sym2 V) :
      (∑ t ∈ full, g t * reserveRealFaceInc (univ.image t) e) =
        if e ∈ H.G.edgeSet then
          1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0 := by
    have hInject : Function.Injective order := by
      intro T S h
      apply Subtype.ext
      rw [← hOrder T, ← hOrder S, h]
    rw [← hLoad, show full = (allowed G F).attach.image order from rfl,
      sum_image (g := order) (fun _ _ _ _ he => hInject he)]
    simp only [g,hOrder]
    rw [sum_attach (f := fun T : Finset V => source T * reserveRealFaceInc T e), sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases h : e ∈ triEdges T <;> simp [reserveRealFaceInc,h]
  exact reserve_diffuseSeed_of_physical_schedule hLab hSupply hm hn hc hc₁ hScale full hFull
    w g hC hLower hUpper hA hSlack hStart (fun t ht => hBound _ (hFull t ht)) hExact

#print axioms reserve_diffuseSeed_of_unordered_full_lift

end

end DLP.PaperC
