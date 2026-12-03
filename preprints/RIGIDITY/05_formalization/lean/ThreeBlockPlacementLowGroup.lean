import ThreeBlockPlacementCountOrder

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

private theorem placement_load_sum_le_real (types : List (PlacementDemand cell))
    (u : V) (x : C) (d : ℝ) (hd : 0 ≤ d) (q : ℕ) (hLen : types.length ≤ q)
    (hBound : ∀ P ∈ types, (P.directedLoad u x : ℝ) ≤ d) :
    (placementLoadSum types u x : ℝ) ≤ q*d := by
  have hSum (ts : List (PlacementDemand cell)) (h : ∀ P ∈ ts, P ∈ types) :
      (placementLoadSum ts u x : ℝ) ≤ ts.length*d := by
    induction ts with
    | nil => simp [placementLoadSum]
    | cons P ps ih =>
        have hHead := hBound P (h P List.mem_cons_self)
        have hTail := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
        simp only [placementLoadSum,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,
          Nat.cast_succ,add_mul,one_mul] at hTail ⊢
        linarith only [hHead,hTail]
  exact (hSum types (fun _ h => h)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLen) hd)

/-- The low crossing cutoff is linear in the smallest participating
cell. It follows that both normalized pair densities and directed
losses are small in the orientations used by the later phases. -/
theorem placement_low_group_bounds (current : Finset C)
    (types : List (PlacementDemand cell)) (size : C → ℝ) (q : ℕ) {m M R W τ ε : ℝ}
    (hm : 0 < m) (hR : 0 ≤ R) (hW : 0 ≤ W) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hLen : types.length ≤ q)
    (hSize : ∀ P ∈ types, ∀ x, P.Contains x → m ≤ size x)
    (hCurrent : ∀ x ∈ current, size x ≤ M)
    (hLater : ∀ P ∈ types, ∀ x, P.Contains x → x ∉ current → M ≤ ε*size x)
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hLow : ∀ P ∈ types,
      ((∀ x, P.Contains x → x ∈ current) ∧ (P.count : ℝ) ≤ τ*m^2) ∨
      ((∃ x ∈ current, P.Contains x) ∧ ∀ x, P.Contains x → (P.count : ℝ) ≤ R*size x)) :
    (∀ P ∈ types, ∀ x y, P.Contains x → P.Contains y →
      (P.count : ℝ)/(size x*size y) ≤ max τ (R/m)) ∧
    (∀ u x, (placementLoadSum types u x : ℝ) ≤ q*(R+τ*m+W)) ∧
    (∀ u x, (cell u ∉ current ∨ x ∉ current) →
      (placementLoadSum types u x : ℝ) ≤ q*(R+W)) ∧
    (∀ u x, cell u ∉ current → x ∉ current →
      (placementLoadSum types u x : ℝ) ≤ q*(ε*R+W)) := by
  have hPos (P) (hp : P ∈ types) (x) (hx : P.Contains x) : 0 < size x :=
    hm.trans_le (hSize P hp x hx)
  have hDegree (P : PlacementDemand cell) (hp : P ∈ types) (u : V) (x : C) (B : ℝ) (hB : 0 ≤ B)
      (hBound : P.Contains (cell u) → P.Contains x → (P.count : ℝ) ≤ B*size (cell u)) :
      (P.directedLoad u x : ℝ) ≤ B+W := by
    by_cases hx : P.Contains x
    · by_cases hu : P.Contains (cell u)
      · have hDiv : (P.count : ℝ)/size (cell u) ≤ B :=
          (div_le_iff₀ (hPos P hp _ hu)).2 (hBound hu hx)
        exact (Nat.cast_le.mpr (P.directedLoad_le_degree u x)).trans
          ((hWidth P hp u hu).trans (add_le_add hDiv le_rfl))
      · have h₁ : P.first u = 0 := Nat.eq_zero_of_not_pos
          (fun h => hu (Or.inl (P.firstSupport u h).symm))
        have h₂ : P.second u = 0 := Nat.eq_zero_of_not_pos
          (fun h => hu (Or.inr (Or.inl (P.secondSupport u h).symm)))
        have h₃ : P.third u = 0 := Nat.eq_zero_of_not_pos
          (fun h => hu (Or.inr (Or.inr (P.thirdSupport u h).symm)))
        have he := P.directedLoad_le_degree u x
        simp only [PlacementDemand.degree,h₁,h₂,h₃,Nat.add_zero] at he
        simpa only [Nat.eq_zero_of_le_zero he,Nat.cast_zero] using add_nonneg hB hW
    · have he : P.directedLoad u x = 0 :=
        ite_eq_right (fun h : P.Contains x ∧ cell u ≠ x => hx h.1)
      rw [he,Nat.cast_zero]
      exact add_nonneg hB hW
  refine ⟨?_,?_,?_,?_⟩
  · intro P hp x y hx hy
    have hX := hPos P hp x hx
    have hY := hPos P hp y hy
    have hXY := mul_pos hX hY
    rcases hLow P hp with ⟨_,hP⟩ | ⟨_,hP⟩
    · have hd : m^2 ≤ size x*size y := by
        rw [pow_two]
        exact mul_le_mul (hSize P hp x hx) (hSize P hp y hy) hm.le hX.le
      exact ((div_le_iff₀ hXY).2 (hP.trans (mul_le_mul_of_nonneg_left hd hτ))).trans (le_max_left _ _)
    · have hDiv : (P.count : ℝ)/(size x*size y) ≤ R/size y := by
        apply (div_le_iff₀ hXY).2
        have he : (R/size y)*(size x*size y) = R*size x := by field_simp [hY.ne'] <;> ring
        rw [he]
        exact hP x hx
      exact hDiv.trans ((div_le_div_of_nonneg_left hR hm (hSize P hp y hy)).trans (le_max_right _ _))
  · intro u x
    apply placement_load_sum_le_real types u x _ (by positivity) q hLen
    intro P hp
    apply hDegree P hp u x _ (by positivity)
    intro hu _
    rcases hLow P hp with ⟨_,hP⟩ | ⟨_,hP⟩
    · have ht := mul_le_mul_of_nonneg_left (hSize P hp _ hu) (by positivity : 0 ≤ τ*m)
      have hr := mul_nonneg hR (hPos P hp _ hu).le
      nlinarith only [hP,ht,hr]
    · have ht := mul_nonneg (mul_nonneg hτ hm.le) (hPos P hp _ hu).le
      nlinarith only [hP _ hu, ht]
  · intro u x hOut
    apply placement_load_sum_le_real types u x _ (by positivity) q hLen
    intro P hp
    apply hDegree P hp u x R hR
    intro hu hx
    rcases hLow P hp with ⟨hP,_⟩ | ⟨_,hP⟩
    · exact (hOut.elim (fun h => h (hP _ hu)) (fun h => h (hP _ hx))).elim
    · exact hP _ hu
  · intro u x hu _
    apply placement_load_sum_le_real types u x _ (by positivity) q hLen
    intro P hp
    apply hDegree P hp u x _ (mul_nonneg hε hR)
    intro hU _
    rcases hLow P hp with ⟨hP,_⟩ | ⟨⟨a,ha,hA⟩,hP⟩
    · exact (hu (hP _ hU)).elim
    · have hh := mul_le_mul_of_nonneg_left ((hCurrent a ha).trans (hLater P hp _ hU hu)) hR
      calc
        _ ≤ R*size a := hP a hA
        _ ≤ R*(ε*size (cell u)) := hh
        _ = (ε*R)*size (cell u) := by ring

/-- The scale separation and the minimum group order absorb the
linear low-count cutoff in the pair-density bound. -/
theorem placement_choose_low_group_ratio {B F W δ : ℝ}
    (hB : 0 < B) (hF : 0 ≤ F) (hW : 0 ≤ W) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∃ m₀ > 0, ∀ m ε E : ℝ,
      m₀ ≤ m → ε ≤ ε₀ → E ≤ ε*m → B*(E+F+W+1)/m ≤ δ := by
  let ε₀ := δ/(2*B)
  let m₀ := 1+2*B*(F+W+1)/δ
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hm₀ : 0 < m₀ := by dsimp [m₀]; positivity
  refine ⟨ε₀,hε₀,m₀,hm₀,?_⟩
  intro m ε E hm hε hEarly
  have hm' := hm₀.trans_le hm
  have hE : B*E ≤ (δ/2)*m := by
    have h := mul_le_mul_of_nonneg_right (hEarly.trans (mul_le_mul_of_nonneg_right hε hm'.le)) hB.le
    have he : ε₀*B = δ/2 := by dsimp [ε₀]; field_simp [hB.ne']
    rw [mul_right_comm _ m B,he] at h
    simpa only [mul_comm E B] using h
  have hF' : B*(F+W+1) ≤ (δ/2)*m := by
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ δ/2 by positivity)
    have he : δ/2*m₀ = δ/2+B*(F+W+1) := by dsimp [m₀]; field_simp [hδ.ne'] <;> ring
    rw [he] at h
    linarith only [h,hδ]
  apply (div_le_iff₀ hm').2
  nlinarith only [hE,hF']

#print axioms placement_low_group_bounds
#print axioms placement_choose_low_group_ratio

end

end DLP.PaperC
