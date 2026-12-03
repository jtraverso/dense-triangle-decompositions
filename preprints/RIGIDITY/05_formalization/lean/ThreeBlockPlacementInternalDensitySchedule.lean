import ThreeBlockPlacementUniformPostLow
import ThreeBlockReserveDensityGaps

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {C : Type} [Fintype C] [LinearOrder C]

/-- Choose the internal density intervals after the cutoff multiplier.
The lower endpoint of an interval fits the low-type density bound and
all the post-low thresholds at its upper endpoint. -/
theorem placement_choose_internal_density_schedule (q W F₀ : ℕ) (hq : 0 < q)
    {K Λ thinMax : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (hThin : 0 < thinMax) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → ∀ current : Finset C,
      ∃ a : ℕ → ℝ, a 0 = 1 ∧ StrictAnti a ∧ (∀ i, 0 < a i) ∧
        ∃ ε₀ > 0, ∃ m₀ > 0, ∃ N₀ : ℕ, ∀ i ≤ q, a (i+1) ≤ thinMax ∧
          ∀ k ≤ q, ∀ T ∈ placementScaleTemplates current,
            PlacementPostLowGroupAt (J := Fin k) q W F₀ B current (T : Set _)
              (1/(K*Λ)) (min 1 (a i/Λ^2)) (a i/(K*Λ)^2) ε₀ (a (i+1)) m₀ N₀ := by
  have hKΛ : 1 ≤ K*Λ := one_le_mul_of_one_le_of_one_le hK hΛ
  have hη : 0 < 1/(K*Λ) ∧ 1/(K*Λ) ≤ 1 :=
    ⟨one_div_pos.mpr (zero_lt_one.trans_le hKΛ),(div_le_one (zero_lt_one.trans_le hKΛ)).mpr hKΛ⟩
  obtain ⟨B₀,hB₀,hPost⟩ := placement_uniform_post_low_family (C := C) q W F₀ hq hη
  refine ⟨B₀,hB₀,?_⟩
  intro B hB current
  have hΛ' : 0 < Λ := zero_lt_one.trans_le hΛ
  have hEach (x : {x : ℝ // 0 < x}) :=
    hPost B hB current (γ := min 1 ((x : ℝ)/Λ^2)) (θ := (x : ℝ)/(K*Λ)^2)
      ⟨lt_min zero_lt_one (div_pos x.2 (pow_pos hΛ' 2)),min_le_left _ _⟩
      (div_pos x.2 (pow_pos (zero_lt_one.trans_le hKΛ) 2))
  choose ε hε τ hτ m hm N hComplete using hEach
  let tolerance (x : ℝ) := if hx : 0 < x then min (τ ⟨x,hx⟩) thinMax else 1
  obtain ⟨a,ha,haStrict,haPos,haTol⟩ := reserve_choose_density_gaps zero_lt_one tolerance
    (fun x hx => by simpa only [tolerance,dite_eq_left hx] using lt_min (hτ ⟨x,hx⟩) hThin)
  let S := range (q+1)
  have hz : 0 ∈ S := mem_range.mpr (Nat.zero_lt_succ _)
  have hS : S.Nonempty := ⟨0,hz⟩
  let cut (i : ℕ) : {x : ℝ // 0 < x} := ⟨a i,haPos i⟩
  let ε₀ := S.inf' hS (fun i => ε (cut i))
  let m₀ := S.sup' hS (fun i => m (cut i))
  let N₀ := S.sup (fun i => N (cut i))
  have hε₀ : 0 < ε₀ := by simpa only [ε₀,lt_inf'_iff] using (fun i (_ : i ∈ S) => hε (cut i))
  refine ⟨a,ha,haStrict,haPos,ε₀,hε₀,m₀,(hm (cut 0)).trans_le (le_sup' (fun j => m (cut j)) hz),N₀,?_⟩
  intro i hi
  have hi' : i ∈ S := mem_range.mpr (Nat.lt_succ_of_le hi)
  have hCut : a (i+1) ≤ min (τ (cut i)) thinMax := by
    simpa only [tolerance,dite_eq_left (haPos i),cut] using haTol i
  refine ⟨hCut.trans (min_le_right _ _),?_⟩
  intro k hk T hT
  exact placement_post_low_at_mono (C := C) (J := Fin k) (current := current) (Fₛ := (T : Set _))
    (inf'_le (fun j => ε (cut j)) hi') (hCut.trans (min_le_left _ _))
    (le_sup' (fun j => m (cut j)) hi') (le_sup (f := fun j => N (cut j)) hi') (hComplete (cut i) k hk T hT)

/-- Choose one cut for the internal counts on the scale, in units
of the square of the minimum cell order. -/
theorem placement_pick_internal_cut {V J : Type} [Fintype V] [Fintype J]
    {cell : V → C} (current : Finset C) (demand : J → PlacementDemand cell)
    (q : ℕ) (hJ : Fintype.card J ≤ q) {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ) (ha : StrictAnti a) :
    ∃ k ≤ q, ∀ i, (∀ x, (demand i).Contains x → x ∈ current) →
      ((demand i).count : ℝ) ≤ a (k+1)*m^2 ∨ a k*m^2 ≤ ((demand i).count : ℝ) := by
  let inside := (univ : Finset J).filter (fun i => ∀ x, (demand i).Contains x → x ∈ current)
  obtain ⟨k,hk,hGap⟩ := reserve_classify_pair_rates inside (fun i => ((demand i).count : ℝ)/m^2) a ha
  refine ⟨k,(Nat.lt_succ_iff.mp hk).trans ((card_le_univ _).trans hJ),?_⟩
  intro i hi
  rcases hGap i (mem_filter.mpr ⟨mem_univ _,hi⟩) with hThin | hBulk
  · exact Or.inl ((div_lt_iff₀ (pow_pos hm _)).mp hThin).le
  · exact Or.inr ((le_div_iff₀ (pow_pos hm _)).mp hBulk)

#print axioms placement_choose_internal_density_schedule
#print axioms placement_pick_internal_cut

end

end DLP.PaperC
