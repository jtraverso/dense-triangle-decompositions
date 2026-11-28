module

public import R11WeightedLocalLemma

@[expose] public section

namespace DLP.Round11
open Finset Pseudorandom

noncomputable section
open Classical

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

set_option maxHeartbeats 1900000 in
/-- Functions depending on opposite sides of a coordinate cut are
independent under the finite product law. -/
theorem product_local_expectations {p : ι → Ω → ℝ} (hp : IsPMF p)
    (S : Finset ι) (f g : (ι → Ω) → ℝ)
    (hf : ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b)
    (hg : ∀ a b, (∀ i ∉ S, a i = b i) → g a = g b) :
    pE p (fun ω => f ω*g ω) = pE p f*pE p g := by
  let L := {i : ι // i ∈ S} → Ω
  let R := {i : ι // i ∉ S} → Ω
  let e : (ι → Ω) ≃ L × R := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Ω)
  let b₀ : Ω := Classical.choice ‹Nonempty Ω›
  let f₀ (a : L) := f (e.symm (a,fun _ => b₀))
  let g₀ (b : R) := g (e.symm (fun _ => b₀,b))
  let p₁ (i : {i : ι // i ∈ S}) := p i.val
  let p₂ (i : {i : ι // i ∉ S}) := p i.val
  have h₁ : IsPMF p₁ := ⟨fun i => hp.1 i.val,fun i => hp.2 i.val⟩
  have h₂ : IsPMF p₂ := ⟨fun i => hp.1 i.val,fun i => hp.2 i.val⟩
  have hF (ω : ι → Ω) : f ω = f₀ (e ω).1 := by
    apply hf
    intro i hi
    simp [e,Equiv.piEquivPiSubtypeProd,hi]
  have hG (ω : ι → Ω) : g ω = g₀ (e ω).2 := by
    apply hg
    intro i hi
    simp [e,Equiv.piEquivPiSubtypeProd,hi]
  have heval (F : L → ℝ) (G : R → ℝ) :
      pE p (fun ω => F (e ω).1*G (e ω).2) = pE p₁ F*pE p₂ G := by
    unfold pE
    calc
      _ = ∑ pair : L × R, (pw p₁ pair.1*F pair.1)*(pw p₂ pair.2*G pair.2) := by
        apply Fintype.sum_equiv e
        intro ω
        have hx : pw p ω = pw p₁ (e ω).1 * pw p₂ (e ω).2 := by
          have hl (i : {i : ι // i ∈ S}) : (e ω).1 i = ω i.val := rfl
          have hr (i : {i : ι // i ∉ S}) : (e ω).2 i = ω i.val := rfl
          simp only [pw,p₁,p₂,hl,hr]
          have he : (∏ i : ↥S, p i.val (ω i.val)) =
              ∏ i ∈ @univ (↥S) (Subtype.fintype (fun x => x ∈ S)), p i.val (ω i.val) :=
            congrArg (fun F : Fintype (↥S) => ∏ i ∈ @univ _ F, p i.val (ω i.val)) (Subsingleton.elim _ _)
          rw [he]
          exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun i => p i (ω i))).symm
        rw [hx]
        ring
      _ = _ := by
        rw [Fintype.sum_prod_type,sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
  have hF' : pE p f = pE p₁ f₀ := by
    have h : f = fun ω => f₀ (e ω).1 * 1 := by funext ω; rw [mul_one,hF]
    rw [h,heval f₀ (fun _ => 1),pE_const h₂,mul_one]
  have hG' : pE p g = pE p₂ g₀ := by
    have h : g = fun ω => 1 * g₀ (e ω).2 := by funext ω; rw [one_mul,hG]
    rw [h,heval (fun _ => 1) g₀,pE_const h₁,one_mul]
  rw [hF',hG']
  have h : (fun ω => f ω*g ω) = fun ω => f₀ (e ω).1*g₀ (e ω).2 := by
    funext ω
    rw [hF,hG]
  rw [h,heval]

/-- The weighted local lemma with dependency neighborhoods supplied
by the supports of the bad events. -/
theorem weighted_local_events {I : Type*} [DecidableEq I] {p : ι → Ω → ℝ} (hp : IsPMF p)
    (events : Finset I) (bad : I → (ι → Ω) → Prop) (support : I → Finset ι) (x : I → ℝ)
    (hloc : ∀ i ∈ events, ∀ a b, (∀ k ∈ support i, a k = b k) → (bad i a ↔ bad i b))
    (hx : ∀ i ∈ events, 0 ≤ x i ∧ x i < 1)
    (hprob : ∀ i ∈ events, pProb p (bad i) ≤ x i/2)
    (hnear : ∀ i ∈ events, (∑ j ∈ events.filter (fun j => ¬Disjoint (support i) (support j)), x j) ≤ 1/2) :
    0 < pProb p (fun ω => ∀ i ∈ events, ¬bad i ω) := by
  let near (i : I) := events.filter (fun j => ¬Disjoint (support i) (support j))
  refine weighted_local_lemma hp events bad near x hx hprob ?_ ?_
  · intro i hi
    rw [inter_eq_right.mpr (filter_subset _ _)]
    exact hnear i hi
  · intro i hi J hJ hnot hdis
    let f (ω : ι → Ω) : ℝ := @ite ℝ (bad i ω) (Classical.propDecidable _) 1 0
    let g (ω : ι → Ω) : ℝ := @ite ℝ (∀ j ∈ J, ¬bad j ω) (Classical.propDecidable _) 1 0
    have hf (a b : ι → Ω) (h : ∀ k ∈ support i, a k = b k) : f a = f b := by
      exact if_congr (hloc i hi a b h) rfl rfl
    have hg (a b : ι → Ω) (h : ∀ k ∉ support i, a k = b k) : g a = g b := by
      have hj (j : I) (hj : j ∈ J) : bad j a ↔ bad j b := by
        apply hloc j (hJ hj) a b
        intro k hk
        apply h k
        intro hi'
        exact Finset.disjoint_left.mp hdis hj (mem_filter.mpr ⟨hJ hj,
          fun h' => Finset.disjoint_left.mp h' hi' hk⟩)
      letI : Decidable (∀ j ∈ J, ¬bad j a) := Classical.propDecidable _
      letI : Decidable (∀ j ∈ J, ¬bad j b) := Classical.propDecidable _
      exact if_congr ⟨fun h j hj' hjb => h j hj' ((hj j hj').2 hjb),
        fun h j hj' hja => h j hj' ((hj j hj').1 hja)⟩ rfl rfl
    have hfg := product_local_expectations hp (support i) f g hf hg
    have he : pProb p (fun ω => bad i ω ∧ ∀ j ∈ J, ¬bad j ω) = pE p (fun ω => f ω*g ω) := by
      apply pProb_eq_pE
      · rintro ω ⟨ha,hb⟩
        have hfa : f ω = 1 := ite_eq_left ha
        have hgb : g ω = 1 := ite_eq_left hb
        rw [hfa,hgb,one_mul]
      · intro ω h
        by_cases h' : bad i ω
        · have h'' : ¬∀ j ∈ J, ¬bad j ω := fun hB => h ⟨h',hB⟩
          simp [f,g,h',h'']
        · simp [f,h']
    rw [he,hfg] <;> rfl

end
end DLP.Round11

#print axioms DLP.Round11.product_local_expectations
#print axioms DLP.Round11.weighted_local_events
