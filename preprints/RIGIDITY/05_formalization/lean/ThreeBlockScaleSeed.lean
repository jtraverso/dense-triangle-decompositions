import ThreeBlockScaleEstimates
import ThreeBlockTemplateHostLift
import ThreeBlockReserveRealSource
import ThreeBlockReserveUnorderedSeed

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {I J : Type} [Fintype I]

local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
local instance (priority := 2000) {X : I → Type} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

def ReserveScaleSeedConclusion (I J : Type) [Fintype I] (η γ θ c ζ C : ℝ) : Prop :=
      ∀ (X : I → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
        (G H : Host (Sigma X) J) (F : Set (Multiset J)) (P : I → I → I → Bool)
        (m : ℕ) (w : Finset (Sigma X) → ℝ),
        0 < Fintype.card (Sigma X) →
        (∀ i, η * Fintype.card (Sigma X) ≤ (Fintype.card (X i) : ℝ)) →
        (∀ x y z, P y x z = P x y z) → (∀ x y z, P x z y = P x y z) →
        (∀ x y z (a : X x) (b : X y) (d : X z),
          IsAllowed G F {⟨x,a⟩,⟨y,b⟩,⟨z,d⟩} ↔ P x y z) →
        H.G ≤ G.G → H.lab = G.lab → IsPhysical G F (edges H) →
        ReserveCloneSupply H F m → 0 < m → c * Fintype.card (Sigma X) ≤ (m : ℝ) →
        (∀ T, IsAllowed H F T →
          θ / Fintype.card (Sigma X) ≤ w T ∧
            w T ≤ (1 / (η^3 * γ^3)) / Fintype.card (Sigma X)) →
        (∀ e ∈ H.G.edgeSet,
          |(∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) - 1| ≤ ζ / γ^2) →
        ∃ ψ, IsDiffuseSeed H F C ψ

/-- A single positive count tolerance works throughout one comparable
scale. Lift the residual in the full template and apply the verified
matrix on the reserve. All constants are fixed before choosing the cell
sizes and the graph on the reserve. -/
theorem reserve_scale_diffuse_seed (η γ θ c : ℝ)
    (hη : 0 < η) (hγ : 0 < γ) (hθ : 0 < θ) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ (ζ C : ℝ), 0 < ζ ∧ 1 ≤ C ∧ ReserveScaleSeedConclusion I J η γ θ c ζ C := by
  obtain ⟨L,hL,hLift⟩ := template_host_bounded_lift (I := I) (J := J) η hη
  let B : ℝ := 150 * (1 / c)^3
  let U : ℝ := 1 / (η^3 * γ^3)
  let C : ℝ := max 1 (max (2 / θ) (U + θ/2))
  let ζ : ℝ := θ * γ^2 / (2 * (L + 1) * B)
  have hB : 0 < B := by dsimp [B]; positivity
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hLower : 2 / C ≤ θ := by
    have hct : 2 / θ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    apply (div_le_iff₀ hCpos).2
    simpa only [mul_comm] using (div_le_iff₀ hθ).1 hct
  have hUpper : U + θ / 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ζ,C,hζ,hC,?_⟩
  intro X _ _ G H F P m w hn hCell hP₁ hP₂ hP hSub hLab hp hSupply hm hScale hStart hErr
  let n : ℝ := Fintype.card (Sigma X)
  let ρ := ζ / γ^2
  let f (e : Sym2 (Sigma X)) : ℝ := if e ∈ H.G.edgeSet then
    1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0
  have hnR : 0 < n := by
    dsimp [n]
    exact_mod_cast hn
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hSize (i : I) : η * n ≤ (Fintype.card (X i) : ℝ) ∧ (Fintype.card (X i) : ℝ) ≤ n := by
    refine ⟨hCell i, ?_⟩
    dsimp [n]
    exact_mod_cast Fintype.card_le_of_injective (Sigma.mk i : X i → Sigma X)
      (fun _ _ he => by cases he; rfl)
  have hf (e : Sym2 (Sigma X)) : |f e| ≤ ρ := by
    by_cases he : e ∈ H.G.edgeSet
    · simpa only [f,ite_eq_left he,abs_sub_comm,ρ] using hErr e he
    · simpa only [f,ite_eq_right he,abs_zero] using hρ
  have hsrc : ∃ g : Finset (Sigma X) → ℝ, ∀ e,
      (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), g T) = f e := by
    obtain ⟨g,hg⟩ := reserve_initial_residual_real_span hSub hLab hp w
    refine ⟨g,?_⟩
    intro e
    change (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), g T) =
      if e ∈ H.G.edgeSet then
        1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0
    convert hg e using 1 <;> congr
  obtain ⟨source,hLoad,hBound⟩ := hLift X G F P f n ρ hnR hρ hSize hP₁ hP₂ hP hf hsrc
  have hSlack : (L * ρ / n) * B ≤ (θ / 2) / n :=
    reserve_scale_correction_slack hL hB hγ hθ hnR le_rfl
  refine reserve_diffuseSeed_of_unordered_full_lift hLab.symm hSupply hm hn hc hc₁ hScale
    w source hC hLower hUpper (by positivity) hSlack hStart hBound ?_
  intro e
  convert hLoad e using 1 <;> (try dsimp [f]) <;>
    first
    | rfl
    | exact Subsingleton.elim _ _
    | congr 3 <;> exact Subsingleton.elim _ _
    | by_cases he : e ∈ H.G.edgeSet <;>
        simp only [he,ite_true,ite_false] <;>
        congr 3 <;> exact Subsingleton.elim _ _

/-- Use the minimum cell fraction, pair density, and normalized bulk
count of a group from the scale induction. Its total order is the order
of the sigma type in `ReserveScaleSeedConclusion`. -/
theorem reserve_group_diffuse_seed (K Λ θ c : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ) (hθ : 0 < θ) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 1 ≤ C ∧
      ReserveScaleSeedConclusion I J (1 / (K * Λ)) (θ / Λ^2) (θ / (K * Λ)^2) c ζ C :=
  reserve_scale_diffuse_seed _ _ _ c (by positivity) (by positivity) (by positivity) hc hc₁

#print axioms reserve_scale_diffuse_seed
#print axioms reserve_group_diffuse_seed

end

end DLP.PaperC
