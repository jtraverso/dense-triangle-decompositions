import ThreeBlockTemplateCentering

namespace DLP.PaperC

open Finset

noncomputable section

variable {I : Type*} (X : I → Type*) [∀ i, Fintype (X i)]

/-- The total demand on one pair of cells. -/
def templateBlockMass (F : ∀ x y, X x → X y → ℝ) (x y : I) : ℝ :=
  ∑ u : X x, ∑ v : X y, F x y u v

/-- The demand at one link vertex after subtracting the block mean. -/
def templateLinkDemand (F : ∀ x y, X x → X y → ℝ) (x y : I) (u : X x) : ℝ :=
  (∑ v : X y, F x y u v) - templateBlockMass X F x y / Fintype.card (X x)

/-- The weight of a face on the full template. Each pair sends its centered
block through its selected completing cell, if it has one. -/
def templateFaceWeight [DecidableEq I] (F : ∀ x y, X x → X y → ℝ)
    (q : I → I → I → ℝ) (l : ∀ x : I, I → I → X x → ℝ)
    (route : I → I → Option I) (x y z : I) (u : X x) (v : X y) (w : X z) : ℝ :=
  let m (i : I) : ℝ := Fintype.card (X i)
  q x y z / (m x * m y * m z) +
    l x y z u / (m y * m z) + l y x z v / (m x * m z) +
    l z x y w / (m x * m y) +
    (if route x y = some z then template_centered (F x y) u v / m z else 0) +
    (if route x z = some y then template_centered (F x z) u w / m y else 0) +
    (if route y z = some x then template_centered (F y z) v w / m x else 0)

variable [∀ i, Nonempty (X i)] [Fintype I] [DecidableEq I]

/-- The assembled weights satisfy every edge load across all the cells
simultaneously. Only the quotient and link equations on cell types and the
choice of a completing type for each nonzero block are needed. -/
theorem templateFaceWeight_load (F : ∀ x y, X x → X y → ℝ)
    (q : I → I → I → ℝ) (l : ∀ x : I, I → I → X x → ℝ)
    (route : I → I → Option I)
    (hsymm : ∀ x y u v, F y x v u = F x y u v)
    (hq : ∀ x y, (∑ z, q x y z) = templateBlockMass X F x y)
    (hl : ∀ x y u, (∑ z, l x y z u) = templateLinkDemand X F x y u)
    (hzero : ∀ x y z, (∑ u, l x y z u) = 0)
    (hroute : ∀ x y, route x y = none → ∀ u v, F x y u v = 0)
    (x y : I) (u : X x) (v : X y) :
    (∑ z : I, ∑ w : X z, templateFaceWeight X F q l route x y z u v w) =
      F x y u v := by
  let m (i : I) : ℝ := Fintype.card (X i)
  have hc₁ (z : I) : (∑ _ : X z, q x y z / (m x * m y * m z)) =
      q x y z / (m x * m y) := template_constant_lift (X := X x) (Y := X y) (Z := X z) _
  have hc₂ (z : I) : (∑ _ : X z, l x y z u / (m y * m z)) = l x y z u / m y :=
    (template_link_lift (X := X x) (Y := X y) (Z := X z) _ (hzero x y z)).1 u
  have hc₃ (z : I) : (∑ _ : X z, l y x z v / (m x * m z)) = l y x z v / m x :=
    (template_link_lift (X := X y) (Y := X x) (Z := X z) _ (hzero y x z)).1 v
  have hc₄ (z : I) : (∑ w : X z, l z x y w / (m x * m y)) = 0 :=
    (template_link_lift (Y := X x) (Z := X y) _ (hzero z x y)).2.2
  have hm₁ (z : I) : (∑ _ : X z, if route x y = some z then
      template_centered (F x y) u v / m z else 0) =
      if route x y = some z then template_centered (F x y) u v else 0 := by
    split_ifs with h
    · exact (template_centered_lift (Z := X z) (F x y)).1 u v
    · simp
  have hm₂ (z : I) : (∑ w : X z, if route x z = some y then
      template_centered (F x z) u w / m y else 0) = 0 := by
    split_ifs
    · exact (template_centered_lift (Z := X y) (F x z)).2.1 u
    · simp
  have hm₃ (z : I) : (∑ w : X z, if route y z = some x then
      template_centered (F y z) v w / m x else 0) = 0 := by
    split_ifs
    · exact (template_centered_lift (Z := X x) (F y z)).2.1 v
    · simp
  have hm : (∑ z : I, if route x y = some z then template_centered (F x y) u v else 0) =
      template_centered (F x y) u v := by
    cases h : route x y with
    | none =>
      have hf : F x y = 0 := by
        funext a b
        exact hroute x y h a b
      simp [hf, template_centered]
    | some a => simp
  have hmass : templateBlockMass X F y x = templateBlockMass X F x y := by
    simp only [templateBlockMass, hsymm x y]
    exact sum_comm
  change (∑ z : I, ∑ w : X z, (
    q x y z / (m x * m y * m z) +
    l x y z u / (m y * m z) + l y x z v / (m x * m z) +
    l z x y w / (m x * m y) +
    (if route x y = some z then template_centered (F x y) u v / m z else 0) +
    (if route x z = some y then template_centered (F x z) u w / m y else 0) +
    (if route y z = some x then template_centered (F y z) v w / m x else 0))) = _
  simp only [sum_add_distrib, hc₁, hc₂, hc₃, hc₄, hm₁, hm₂, hm₃, add_zero, hm]
  simp only [div_eq_mul_inv, ← sum_mul, hq, hl]
  unfold templateLinkDemand
  rw [hmass]
  simp only [hsymm x y, templateBlockMass]
  simpa only [div_eq_mul_inv] using template_block_reconstruction (F x y) u v

omit [Fintype I] in
/-- The three link terms and the three routed pair terms contribute bounds
`6C / η^2` and `12 / η`, respectively, to the lift constant. -/
theorem templateFaceWeight_bound (F : ∀ x y, X x → X y → ℝ)
    (q : I → I → I → ℝ) (l : ∀ x : I, I → I → X x → ℝ)
    (route : I → I → Option I) {n η C ρ : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hsize : ∀ i, η * n ≤ (Fintype.card (X i) : ℝ))
    (hF : ∀ x y u v, |F x y u v| ≤ ρ)
    (hq : ∀ x y z, |q x y z| ≤ C * ρ * n^2)
    (hl : ∀ x y z u, |l x y z u| ≤ (2 * C) * ρ * n)
    (x y z : I) (u : X x) (v : X y) (w : X z) :
    |templateFaceWeight X F q l route x y z u v w| ≤
      (C / η^3 + 6 * C / η^2 + 12 / η) * ρ / n := by
  let m (i : I) : ℝ := Fintype.card (X i)
  have hm (i : I) : 0 ≤ m i := (mul_pos hη hn).le.trans (hsize i)
  have hp₂ (i j : I) : (η * n)^2 ≤ m i * m j := by
    rw [pow_two]
    exact mul_le_mul (hsize i) (hsize j) (mul_pos hη hn).le (hm i)
  have hp₃ : (η * n)^3 ≤ m x * m y * m z := by
    rw [pow_succ]
    exact mul_le_mul (hp₂ x y) (hsize z) (mul_pos hη hn).le (mul_nonneg (hm x) (hm y))
  have cb : |q x y z / (m x * m y * m z)| ≤ C * ρ / η^3 / n :=
    template_normalized_weight_bound 2 hn hη hp₃ hC hρ (hq x y z)
  have lb (i j k : I) (a : X i) :
      |l i j k a / (m j * m k)| ≤ (2 * C) * ρ / η^2 / n := by
    exact template_normalized_weight_bound 1 hn hη (hp₂ j k) (by positivity) hρ
      (by simpa only [pow_one] using hl i j k a)
  have mb (i j k : I) (a : X i) (b : X j) :
      |if route i j = some k then template_centered (F i j) a b / m k else 0| ≤
        4 * ρ / η / n := by
    split_ifs
    · have h := template_normalized_weight_bound 0 hn hη
        (show (η * n)^1 ≤ m k by simpa only [pow_one] using hsize k)
        (show 0 ≤ (4 : ℝ) by norm_num) hρ
        (show |template_centered (F i j) a b| ≤ 4 * ρ * n^0 by
          simpa only [pow_zero, mul_one] using (template_block_bounds (F i j) (hF i j)).2.2 a b)
      simpa only [Nat.zero_add, pow_one] using h
    · simpa only [abs_zero] using (show 0 ≤ 4 * ρ / η / n by positivity)
  let a := q x y z / (m x * m y * m z)
  let b := l x y z u / (m y * m z)
  let c := l y x z v / (m x * m z)
  let d := l z x y w / (m x * m y)
  let e := if route x y = some z then template_centered (F x y) u v / m z else 0
  let f := if route x z = some y then template_centered (F x z) u w / m y else 0
  let g := if route y z = some x then template_centered (F y z) v w / m x else 0
  change |a + b + c + d + e + f + g| ≤ _
  calc
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
      linarith only [abs_add_le a b, abs_add_le (a + b) c, abs_add_le (a + b + c) d,
        abs_add_le (a + b + c + d) e, abs_add_le (a + b + c + d + e) f,
        abs_add_le (a + b + c + d + e + f) g]
    _ ≤ C * ρ / η^3 / n + 3 * ((2 * C) * ρ / η^2 / n) + 3 * (4 * ρ / η / n) := by
      change |a| ≤ _ at cb
      have hb : |b| ≤ _ := lb x y z u
      have hc : |c| ≤ _ := lb y x z v
      have hd : |d| ≤ _ := lb z x y w
      have he : |e| ≤ _ := mb x y z u v
      have hf : |f| ≤ _ := mb x z y u w
      have hg : |g| ≤ _ := mb y z x v w
      linarith only [cb, hb, hc, hd, he, hf, hg]
    _ = (C / η^3 + 6 * C / η^2 + 12 / η) * ρ / n := by ring

omit [Fintype I] [∀ i, Nonempty (X i)] in
/-- The face weight is independent of the orientation used to read the
three vertices, provided the quotient and the routes are unoriented. -/
theorem templateFaceWeight_orientation (F : ∀ x y, X x → X y → ℝ)
    (q : I → I → I → ℝ) (l : ∀ x : I, I → I → X x → ℝ)
    (route : I → I → Option I)
    (hF : ∀ x y u v, F y x v u = F x y u v)
    (hq₁ : ∀ x y z, q y x z = q x y z) (hq₂ : ∀ x y z, q y z x = q x y z)
    (hl : ∀ x y z u, l x z y u = l x y z u)
    (hr : ∀ x y, route y x = route x y)
    (x y z : I) (u : X x) (v : X y) (w : X z) :
    templateFaceWeight X F q l route y x z v u w =
      templateFaceWeight X F q l route x y z u v w ∧
    templateFaceWeight X F q l route y z x v w u =
      templateFaceWeight X F q l route x y z u v w := by
  have hc (i j : I) (a : X i) (b : X j) :
      template_centered (F j i) b a = template_centered (F i j) a b := by
    have hf : F j i = fun b a => F i j a b := by
      funext b a
      exact hF i j a b
    rw [hf, template_centered_transpose]
  constructor
  · simp only [templateFaceWeight, hq₁ x y z, hl z x y w, hr x y, hc x y u v,
      mul_comm, mul_assoc]
    ring
  · simp only [templateFaceWeight, hq₂ x y z, hl y x z v, hl z x y w, hr x y, hr x z,
      hc x y u v, hc x z u w, mul_comm, mul_assoc]
    ring

omit [Fintype I] [∀ i, Nonempty (X i)] in
/-- The assembled lift is supported on permitted face types. -/
theorem templateFaceWeight_support (P : I → I → I → Prop)
    (F : ∀ x y, X x → X y → ℝ)
    (q : I → I → I → ℝ) (l : ∀ x : I, I → I → X x → ℝ)
    (route : I → I → Option I)
    (hP₁ : ∀ x y z, P y x z ↔ P x y z)
    (hP₂ : ∀ x y z, P x z y ↔ P x y z)
    (hq : ∀ x y z, ¬ P x y z → q x y z = 0)
    (hl : ∀ x y z, ¬ P x y z → ∀ u, l x y z u = 0)
    (hr : ∀ x y z, route x y = some z → P x y z)
    {x y z : I} (h : ¬ P x y z) (u : X x) (v : X y) (w : X z) :
    templateFaceWeight X F q l route x y z u v w = 0 := by
  have hy : ¬ P y x z := fun hy => h ((hP₁ x y z).1 hy)
  have hz : ¬ P z x y := fun hz => h ((hP₂ x y z).1 ((hP₁ x z y).1 hz))
  have hc₁ : route x y ≠ some z := fun h' => h (hr x y z h')
  have hc₂ : route x z ≠ some y := fun h' => h ((hP₂ x y z).1 (hr x z y h'))
  have hc₃ : route y z ≠ some x := fun h' => hy ((hP₂ y x z).1 (hr y z x h'))
  simp [templateFaceWeight, hq x y z h, hl x y z h u, hl y x z hy v, hl z x y hz w,
    hc₁, hc₂, hc₃]

#print axioms templateFaceWeight_load
#print axioms templateFaceWeight_bound
#print axioms templateFaceWeight_orientation
#print axioms templateFaceWeight_support

end

end DLP.PaperC
