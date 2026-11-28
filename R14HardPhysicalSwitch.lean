module

public import R14SignedGlobalModes

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round15 Round11

noncomputable section
open Classical

variable {V : Type} [Fintype V]

set_option maxHeartbeats 2300000 in
/-- In the trivial-quotient case with hard triangles, R15 produces
an ordinary physical trade with opposite hard parity. The support
bound is absolute and yields an absolute edge bound as well. -/
theorem hard_odd_physical_switch (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 54*10^9 ≤ C.order) (htop : Subsingleton (LatticeQuotient C))
    (hhard : (hardLayer C 4).Nonempty) :
    let H := TypedEncoding.host (ordinaryComplex C)
    let F := TypedEncoding.types (ordinaryComplex C)
    let mark (T : Finset V) : ZMod 2 := if T ∈ hardLayer C 4 then 1 else 0
    ∃ (G : Finset (Sym2 V)) (D₀ D₁ : Finset (Finset V)) (W : Finset V),
      IsDecomposition H F G D₀ ∧ IsDecomposition H F G D₁ ∧
      decompositionParity mark D₀ - decompositionParity mark D₁ = 1 ∧
      W.card ≤ 103854 ∧ (∀ e ∈ G, ∀ v ∈ e, v ∈ W) ∧ G.card ≤ 103854^2 := by
  intro H F mark
  obtain ⟨r,hr,hzero,hOdd,hnorm⟩ := hard_odd_switch_relation C hd h₂ hreg hn htop hhard
  let A := (univ : Finset (Finset V)).filter (fun T => r T ≠ 0)
  let S := A.biUnion id
  have hcardA : (A.card : ℤ) ≤ coefficientL1 r := by
    calc
      (A.card : ℤ) = ∑ _ ∈ A, (1 : ℤ) := by simp
      _ ≤ ∑ T ∈ A, |r T| := sum_le_sum (fun T hT => by
        have h : (0 : ℤ) < |r T| := abs_pos.mpr (mem_filter.mp hT).2
        omega)
      _ ≤ coefficientL1 r := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => abs_nonneg (r T))
  have hcardS : S.card ≤ A.card*3 := by
    apply card_biUnion_le_card_mul
    intro T hT
    have hcl : C.graph.IsNClique 3 T := by by_contra h; exact (mem_filter.mp hT).2 (hr _ h)
    exact hcl.card_eq.le
  have hS : ∀ T, r T ≠ 0 → T ⊆ S := fun T hT e he =>
    mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩,he⟩
  have hcardSz : (S.card : ℤ) ≤ 3*coefficientL1 r := by
    have hs : (S.card : ℤ) ≤ (A.card : ℤ)*3 := by exact_mod_cast hcardS
    linarith
  have hroom : (S.card : ℝ)+54*(coefficientL1 r : ℝ)+4 < (1-4*d₁)*C.order := by
    have hcoef : (1/8 : ℝ) ≤ 1-4*d₁ := by linarith
    have hS' : (S.card : ℝ) ≤ 3*(coefficientL1 r : ℝ) := by exact_mod_cast hcardSz
    have hnorm' : (coefficientL1 r : ℝ) ≤ 1822 := by exact_mod_cast hnorm
    have hN : (0 : ℝ) ≤ C.order := by linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hN]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,W,hW,hg⟩ := signed_global_modes C hd.degree r hr hzero S hS hroom
  have hmark := (hard_signed_occurrence_parity C r).trans hOdd
  obtain ⟨G,D₀,D₁,hD₀,hD₁,hbit,hvert⟩ := hg mark hmark
  have hW' : W.card ≤ 103854 := by omega
  refine ⟨G,D₀,D₁,W,hD₀,hD₁,hbit,hW',hvert,?_⟩
  let img := (W ×ˢ W).image (fun p : V × V => s(p.1,p.2))
  have hs : G ⊆ img := by
    intro e he
    induction e using Sym2.ind with
    | h a b => exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hvert _ he _ (by simp),hvert _ he _ (by simp)⟩,rfl⟩
  calc
    G.card ≤ img.card := card_le_card hs
    _ ≤ (W ×ˢ W).card := card_image_le
    _ = W.card^2 := by rw [card_product,pow_two]
    _ ≤ _ := Nat.pow_le_pow_left hW' 2

end
end DLP.Round14

#print axioms DLP.Round14.hard_odd_physical_switch
