import ThreeBlockPlacementRealizeScale
import ThreeBlockScaleRatioSchedule

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {C : Type} [Fintype C] [LinearOrder C]

theorem placement_scale_at_mono {q W F₀ : ℕ} {current : Finset C}
    {K Λ A b₀ ε₀ ε₁ m₀ m₁ : ℝ} (hε : ε₁ ≤ ε₀) (hm : m₀ ≤ m₁)
    (h : PlacementScaleAt q W F₀ current K Λ A b₀ ε₀ m₀) :
    PlacementScaleAt q W F₀ current K Λ A b₀ ε₁ m₁ := by
  unfold PlacementScaleAt at h ⊢
  intro V I _ cell H F used active types E ε m n size available next hNonempty hCard hCurrent
    hεPos hε' hm' hEarly hCell hMax hOrder hFirst hSep hUsed hSort hLen hAllow hActive hLarge hWidth hLoad
  exact h H F used active types E ε m hNonempty hCard hCurrent hεPos (hε'.trans hε) (hm.trans hm')
    hEarly hCell hMax hOrder hFirst hSep hUsed hSort hLen hAllow hActive hLarge hWidth hLoad

/-- Fix one tolerance and one minimum order for all groups at a given
ratio endpoint, independently of the physical cells and the host. -/
theorem placement_uniform_scale_thresholds (q W F₀ : ℕ) (hq : 0 < q)
    {K Λ A b₀ δ εLow mLow : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (hA : 0 < A)
    (hb₀ : 0 < b₀) (hδ : 0 < δ) (hεLow : 0 < εLow)
    (hBudget : ∀ m ε : ℝ, mLow ≤ m → ε ≤ εLow →
      1/m+W/b₀+2*(2*(ε+F₀/m)+2*(W/A+W*F₀/b₀)+(4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1) :
    ∃ ε₀ > 0, ∃ m₀ > 0, ∀ current : Finset C,
      PlacementScaleAt q W F₀ current K Λ A b₀ ε₀ m₀ := by
  obtain ⟨B,hB,hScale⟩ := placement_realize_scale (C := C) q W F₀ hq hK hΛ hA hb₀ hδ hεLow hBudget
  choose ε hε m hm hEach using hScale B le_rfl
  let s : Finset (Finset C) := univ
  have hs : s.Nonempty := ⟨∅,mem_univ _⟩
  let e := s.inf' hs ε
  let M := s.sup' hs m
  have he : 0 < e := by simpa only [e,lt_inf'_iff] using (fun c (_ : c ∈ s) => hε c)
  refine ⟨e,he,M,(hm ∅).trans_le (le_sup' m (show ∅ ∈ s from mem_univ _)),?_⟩
  intro current
  have hc : current ∈ s := mem_univ _
  have old : PlacementScaleAt q W F₀ current K Λ A b₀ (ε current) (m current) := @hEach current
  exact @placement_scale_at_mono C _ _ q W F₀ current K Λ A b₀ (ε current) e (m current) M
    (inf'_le ε hc) (le_sup' m hc) old

/-- Choose the adjacent-ratio cuts after fixing the tolerance allowed
by a whole group at each preceding endpoint. -/
theorem placement_choose_realization_scale_schedule (K q W F₀ H : ℕ) (hK : 0 < K) (hq : 0 < q)
    {A b₀ δ εLow mLow : ℝ} (hA : 0 < A) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hεLow : 0 < εLow)
    (hBudget : ∀ m ε : ℝ, mLow ≤ m → ε ≤ εLow →
      1/m+W/b₀+2*(2*(ε+F₀/m)+2*(W/A+W*F₀/b₀)+(4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1) :
    ∃ (β : ℕ → ℝ) (L : ℕ), 2 ≤ L ∧ β 0 = 1/2 ∧ StrictAnti β ∧
      (∀ i, 0 < β i ∧ β i ≤ 1) ∧
      ∀ i ≤ K, ∃ e > 0, e ≤ 1/2 ∧ (K : ℝ)*β (i+1) ≤ e/2 ∧
        (∀ m : ℕ, L ≤ m → (H : ℝ) ≤ e*m/2) ∧
        ∀ current : Finset C, PlacementScaleAt q W F₀ current (K : ℝ) (1/(β i)^K) A b₀ e (L : ℝ) := by
  let comp (x : ℝ) := 1/(min 1 x)^K
  have hComp (x : {x : ℝ // 0 < x}) : 1 ≤ comp x := by
    have hx : 0 < min 1 (x : ℝ) := lt_min zero_lt_one x.2
    exact (le_div_iff₀ (pow_pos hx K)).mpr (by simpa using
      (pow_le_one₀ hx.le (min_le_left 1 (x : ℝ)) : (min 1 (x : ℝ))^K ≤ 1))
  have hEach (x : {x : ℝ // 0 < x}) :=
    placement_uniform_scale_thresholds (C := C) q W F₀ hq
      (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK) (hComp x) hA hb₀ hδ hεLow hBudget
  choose e he m hm hPlace using hEach
  let cutTolerance (x : ℝ) := if hx : 0 < x then min (e ⟨x,hx⟩) (1/2) else 1
  let needed (x : ℝ) := if hx : 0 < x then ⌈m ⟨x,hx⟩⌉₊ else 1
  obtain ⟨β,L,_,hβ,hStrict,hRange,hSchedule⟩ :=
    scale_choose_ratio_schedule K H cutTolerance needed
      (fun x hx => by
        simpa only [cutTolerance,dite_eq_left hx] using lt_min (he ⟨x,hx⟩) (show (0 : ℝ) < 1/2 by norm_num))
  let M := max L 2
  refine ⟨β,M,le_max_right _ _,hβ,hStrict,hRange,?_⟩
  intro i hi
  let x : {x : ℝ // 0 < x} := ⟨β i,(hRange i).1⟩
  let e' := min (e x) (1/2)
  have hTol : cutTolerance (β i) = e' := dite_eq_left (hRange i).1
  have hNeed : needed (β i) = ⌈m x⌉₊ := dite_eq_left (hRange i).1
  obtain ⟨hCut,hBounds⟩ := hSchedule i hi
  rw [hTol] at hCut hBounds
  refine ⟨e',lt_min (he x) (by norm_num),min_le_right _ _,hCut,
    fun n hn => (hBounds n ((le_max_left _ _).trans hn)).2,?_⟩
  have hOrder : m x ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hNeed ▸ (hBounds M (le_max_left _ _)).1))
  have hRatio : comp x = 1/(β i)^K := by simp [comp,x,min_eq_right (hRange i).2]
  intro current
  have old : PlacementScaleAt q W F₀ current (K : ℝ) (comp x) A b₀ (e x) (m x) := @hPlace x current
  rw [hRatio] at old
  exact @placement_scale_at_mono C _ _ q W F₀ current (K : ℝ) (1/(β i)^K) A b₀
    (e x) e' (m x) (M : ℝ) (min_le_left _ _) hOrder old

#print axioms placement_uniform_scale_thresholds
#print axioms placement_choose_realization_scale_schedule

end

end DLP.PaperC
