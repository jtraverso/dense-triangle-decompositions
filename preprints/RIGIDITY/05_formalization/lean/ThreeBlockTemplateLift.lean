import ThreeBlockTemplateSolvers

namespace DLP.PaperC

open Finset

noncomputable section

universe u

variable {I : Type*} [Fintype I]

/-- A complete typed template has an exact, uniformly bounded real lift.
The bound is fixed before the cell sizes, permitted triples and demand are
chosen. The input certifies that the demand is in the full incidence image. -/
theorem template_full_bounded_lift (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (X : I → Type u) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (P : I → I → I → Bool) (F : ∀ x y, X x → X y → ℝ) (n ρ : ℝ),
      0 < n → 0 ≤ ρ →
      (∀ i, η * n ≤ (Fintype.card (X i) : ℝ) ∧ (Fintype.card (X i) : ℝ) ≤ n) →
      (∀ x y z, P y x z = P x y z) → (∀ x y z, P x z y = P x y z) →
      (∀ x y a b, |F x y a b| ≤ ρ) →
      (∃ G : ∀ x y z, X x → X y → X z → ℝ,
        (∀ x y z a b c, G y x z b a c = G x y z a b c) ∧
        (∀ x y z a b c, G x z y a c b = G x y z a b c) ∧
        (∀ x y z, ¬ P x y z → ∀ a b c, G x y z a b c = 0) ∧
        (∀ x y a b, (∑ z, ∑ c, G x y z a b c) = F x y a b)) →
      ∃ W : ∀ x y z, X x → X y → X z → ℝ,
        (∀ x y z a b c, W y x z b a c = W x y z a b c) ∧
        (∀ x y z a b c, W y z x b c a = W x y z a b c) ∧
        (∀ x y z, ¬ P x y z → ∀ a b c, W x y z a b c = 0) ∧
        (∀ x y a b, (∑ z, ∑ c, W x y z a b c) = F x y a b) ∧
        (∀ x y z a b c, |W x y z a b c| ≤ A * ρ / n) := by
  classical
  obtain ⟨Q, B, hB, hQ, hQBound⟩ := template_uniform_right_inverse
    (templateQuotientMap : (I → I → I → Bool) → _)
  obtain ⟨L, D, hD, hL, hLBound⟩ := template_uniform_right_inverse
    (fun p : (I → I → I → Bool) × I => templateLinkMap p.1 p.2)
  let C := 6 * B + 2 * D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C / η^3 + 6 * C / η^2 + 12 / η, by positivity, ?_⟩
  intro X _ _ P F n ρ hn hρ hsize hP₁ hP₂ hρF hG
  obtain ⟨G, hG₁, hG₂, hG₀, hGF⟩ := hG
  have hsymm (x y : I) (a : X x) (b : X y) : F y x b a = F x y a b := by
    rw [← hGF y x b a, ← hGF x y a b]
    simp only [hG₁ x y]
  obtain ⟨hRangeQ, hRangeL⟩ := template_marginals_mem_range X P G F hG₁ hG₂ hG₀ hGF
  obtain ⟨route, hr₁, hr₂, hr₀⟩ := template_exists_route X (fun x y z => P x y z) G F
    (fun x y z => by rw [hP₁ x y z]) hG₀ hGF
  let mass : I × I → ℝ := fun e => templateBlockMass X F e.1 e.2
  let root (x : I) (a : X x) (y : I) := ∑ b, F x y a b
  let qa := Q P mass
  let la (x : I) (a : X x) := L (P,x) (fun y => templateLinkDemand X F x y a)
  let q := templateQuotientWeight P qa
  let l (x y z : I) (a : X x) := templateLinkWeight P x (la x a) y z
  have hq (x y : I) : (∑ z, q x y z) = templateBlockMass X F x y :=
    congrFun (hQ P mass hRangeQ) (x,y)
  have hdev (x : I) :
      (∀ a, templateLinkMap P x (la x a) = fun y => templateLinkDemand X F x y a) ∧
      (∑ a, la x a) = 0 := by
    have h := template_link_deviations (templateLinkMap P x) (L (P,x)) (hL (P,x))
      (root x) (hRangeL x)
    have he (a : X x) :
        root x a - (Fintype.card (X x) : ℝ)⁻¹ • ∑ u, root x u =
          fun y => templateLinkDemand X F x y a := by
      funext y
      simp [root, templateLinkDemand, templateBlockMass, Finset.sum_apply, div_eq_mul_inv,
        mul_comm]
    simp only [he] at h
    exact h
  have hl (x y : I) (a : X x) : (∑ z, l x y z a) = templateLinkDemand X F x y a :=
    congrFun ((hdev x).1 a) y
  have hl₀ (x y z : I) : (∑ a, l x y z a) = 0 := by
    have ha (e : I × I) : (∑ a, la x a e) = 0 := by
      simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (hdev x).2 e
    by_cases h : P x y z
    · simp only [l, templateLinkWeight, if_pos h, sum_add_distrib, ha, add_zero]
    · simp only [l, templateLinkWeight, if_neg h, sum_const_zero]
  have massBound (e : I × I) : |mass e| ≤ ρ * n^2 := by
    have h := (template_block_bounds (F e.1 e.2) (hρF e.1 e.2)).1
    change |mass e| ≤ _ at h
    have hm : (Fintype.card (X e.1) : ℝ) * Fintype.card (X e.2) ≤ n * n :=
      mul_le_mul (hsize e.1).2 (hsize e.2).2 (by positivity) hn.le
    exact h.trans (by simpa only [pow_two, mul_comm ρ] using mul_le_mul_of_nonneg_right hm hρ)
  have devBound (x y : I) (a : X x) : |templateLinkDemand X F x y a| ≤ 2 * ρ * n := by
    have h := (template_block_bounds (F x y) (hρF x y)).2.1 a
    have hm := mul_le_mul_of_nonneg_right (hsize y).2 hρ
    unfold templateLinkDemand templateBlockMass
    linarith only [h, hm]
  have haQ (e : I × I × I) : |qa e| ≤ B * (ρ * n^2) :=
    hQBound P mass _ (by positivity) massBound e
  have haL (x : I) (a : X x) (e : I × I) : |la x a e| ≤ D * (2 * ρ * n) :=
    hLBound (P,x) _ _ (by positivity) (fun y => devBound x y a) e
  have hqBound (x y z : I) : |q x y z| ≤ C * ρ * n^2 := by
    let a := qa (x,y,z)
    let b := qa (x,z,y)
    let c := qa (y,x,z)
    let d := qa (y,z,x)
    let e := qa (z,x,y)
    let f := qa (z,y,x)
    change |if P x y z then a + b + c + d + e + f else 0| ≤ _
    split_ifs
    · have hb : |a + b + c + d + e + f| ≤ 6 * (B * (ρ * n^2)) := by
        have ha : |a| ≤ _ := haQ (x,y,z)
        have hb : |b| ≤ _ := haQ (x,z,y)
        have hc : |c| ≤ _ := haQ (y,x,z)
        have hd : |d| ≤ _ := haQ (y,z,x)
        have he : |e| ≤ _ := haQ (z,x,y)
        have hf : |f| ≤ _ := haQ (z,y,x)
        linarith only [ha,hb,hc,hd,he,hf,abs_add_le a b,abs_add_le (a + b) c,
          abs_add_le (a + b + c) d, abs_add_le (a + b + c + d) e,
          abs_add_le (a + b + c + d + e) f]
      refine hb.trans ?_
      calc
        6 * (B * (ρ * n^2)) = (6 * B) * (ρ * n^2) := by ring
        _ ≤ C * (ρ * n^2) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
        _ = C * ρ * n^2 := by ring
    · rw [abs_zero]
      positivity
  have hlBound (x y z : I) (a : X x) : |l x y z a| ≤ (2 * C) * ρ * n := by
    by_cases hp : P x y z
    · simp only [l, templateLinkWeight, if_pos hp]
      refine (abs_add_le _ _).trans (add_le_add (haL x a (y,z)) (haL x a (z,y)) |>.trans ?_)
      calc
        D * (2 * ρ * n) + D * (2 * ρ * n) = (2 * D) * (2 * ρ * n) := by ring
        _ ≤ C * (2 * ρ * n) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
        _ = (2 * C) * ρ * n := by ring
    · simp only [l, templateLinkWeight, if_neg hp, abs_zero]
      positivity
  have hq₁ (x y z : I) : q y x z = q x y z := by
    simp only [q, templateQuotientWeight, hP₁ x y z]
    split_ifs <;> ring
  have hq₂ (x y z : I) : q y z x = q x y z := by
    simp only [q, templateQuotientWeight, hP₂ y x z, hP₁ x y z]
    split_ifs <;> ring
  have hl₁ (x y z : I) (a : X x) : l x z y a = l x y z a := by
    simp only [l, templateLinkWeight, hP₂ x y z]
    split_ifs <;> ring
  refine ⟨templateFaceWeight X F q l route, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z a b c
    exact (templateFaceWeight_orientation X F q l route hsymm hq₁ hq₂ hl₁ hr₁ x y z a b c).1
  · intro x y z a b c
    exact (templateFaceWeight_orientation X F q l route hsymm hq₁ hq₂ hl₁ hr₁ x y z a b c).2
  · intro x y z h a b c
    exact templateFaceWeight_support X (fun x y z => P x y z) F q l route
      (fun x y z => by rw [hP₁ x y z]) (fun x y z => by rw [hP₂ x y z])
      (fun x y z h => by simp [q, templateQuotientWeight, h])
      (fun x y z h a => by simp [l, templateLinkWeight, h]) hr₂ h a b c
  · exact templateFaceWeight_load X F q l route hsymm hq hl hl₀ hr₀
  · exact templateFaceWeight_bound X F q l route hn hη hC hρ
      (fun i => (hsize i).1) hρF hqBound hlBound

#print axioms template_full_bounded_lift

end

end DLP.PaperC
