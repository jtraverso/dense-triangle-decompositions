module

public import R15OrdinaryGeneration
public import R15ShortCycleCertificate

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

universe u
variable {V : Type u} [Fintype V]

private theorem corrected_cycle_norm_le (C : Complex V) {a : V}
    (q : C.graph.Walk a a) (hq : q.IsCycle) (hlen : q.length ≤ 5)
    (e₀ : ↥C.graph.edgeFinset) :
    coefficientL1 (fun j => TypedTriangle.ind q.edges.toFinset j +
      (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j) ≤ 9 := by
  let H := fun j => TypedTriangle.ind q.edges.toFinset j +
    (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j
  have hI (S : Finset (Sym2 V)) (j : Sym2 V) : 0 ≤ TypedTriangle.ind S j := by
    unfold TypedTriangle.ind
    split <;> norm_num
  have hpos (j : Sym2 V) : 0 ≤ H j := by
    exact add_nonneg (hI _ _) (mul_nonneg (by positivity) (hI _ _))
  have hmass : (∑ j, H j) = (q.length : ℤ)+2*(q.length % 3 : ℕ) := by
    dsimp only [H]
    rw [sum_add_distrib,← mul_sum,edge_indicator_mass,edge_indicator_mass,card_singleton,
      Nat.cast_one,mul_one,List.toFinset_card_of_nodup hq.isTrail.edges_nodup,Walk.length_edges]
  change coefficientL1 H ≤ 9
  calc
    _ = ∑ j, H j := sum_congr rfl (fun j _ => abs_of_nonneg (hpos j))
    _ ≤ _ := by rw [hmass]; omega

/-- Quantitative ordinary generation on the physical host. The corrected
non-parent cycles cost at most 457 per unit coefficient, and the remaining
even vector has norm at most ten times the original edge norm. -/
theorem fixed_ordinary_arithmetic_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) :
    ∃ Q : (Sym2 V → ℤ) → (Finset V → ℤ),
      (∀ f, OrdinaryArithmetic C.graph f → Q f ∈ ordinaryCoefficientSubmodule C.graph ∧
        coefficientL1 (Q f) ≤ 607*coefficientL1 f ∧ signedTriangleIncidence (Q f) = f) ∧
      (∀ f g, OrdinaryArithmetic C.graph f → OrdinaryArithmetic C.graph g →
        Q (f+g) = Q f+Q g) := by
  obtain ⟨N,H,hH,hR⟩ := fixed_ordinary_arithmetic_remainder C hdegree hspace e₀
  let S := ordinaryCoefficientSubmodule C.graph
  let x (f : Sym2 V → ℤ) := ∑ e ∈ N, f e • H e
  have hcert (e) (he : e ∈ N) :
      ∃ z ∈ S, coefficientL1 z ≤ 457 ∧ signedTriangleIncidence z = H e := by
    obtain ⟨a,q,hq,hlen,hEq⟩ := hH e he
    rw [hEq]
    exact short_cycle_signed_certificate C hdegree hspace q hq hlen e₀
  let z (e : Sym2 V) := if he : e ∈ N then Classical.choose (hcert e he) else 0
  have hz (e) (he : e ∈ N) : z e ∈ S ∧ coefficientL1 (z e) ≤ 457 ∧
      signedTriangleIncidence (z e) = H e := by
    simpa only [z,dite_eq_left he] using Classical.choose_spec (hcert e he)
  let Z (f : Sym2 V → ℤ) := ∑ e ∈ N, f e • z e
  obtain ⟨R,hcertR,haddR⟩ := fixed_supported_even_certificate C hdegree (by linarith) e₀
  refine ⟨fun f => Z f+R (f-x f),?_,?_⟩
  swap
  · intro f g hf hg
    obtain ⟨hfs,hfe,hfm⟩ := hR f hf
    obtain ⟨hgs,hge,hgm⟩ := hR g hg
    have hx : x (f+g) = x f+x g := by
      simp only [x,Pi.add_apply,add_smul,sum_add_distrib]
    have hZ : Z (f+g) = Z f+Z g := by
      simp only [Z,Pi.add_apply,add_smul,sum_add_distrib]
    have hr : f+g-x (f+g) = (f-x f)+(g-x g) := by rw [hx]; abel
    change Z (f+g)+R (f+g-x (f+g)) = (Z f+R (f-x f))+(Z g+R (g-x g))
    rw [hZ,hr,haddR _ _ hfs hfe hfm hgs hge hgm]
    abel
  intro f hf
  obtain ⟨hSupp,hEven,hMass⟩ := hR f hf
  have hZ : Z f ∈ S := S.sum_mem (fun e he => S.smul_mem (f e) (hz e he).1)
  have hZinc : signedTriangleIncidence (Z f) = x f := by
    dsimp only [Z,x]
    rw [map_sum]
    exact sum_congr rfl (fun e he => by rw [map_smul,(hz e he).2.2])
  have hsubset : (∑ e ∈ N, |f e|) ≤ coefficientL1 f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => abs_nonneg (f e))
  have hsum_bound {I : Type u} [Fintype I] (y : Sym2 V → I → ℤ) (b : ℤ)
      (hb : 0 ≤ b) (hy : ∀ e ∈ N, coefficientL1 (y e) ≤ b) :
      coefficientL1 (∑ e ∈ N, f e • y e) ≤ b*coefficientL1 f := calc
    _ ≤ ∑ e ∈ N, coefficientL1 (f e • y e) := coefficientL1_sum_le _ _
    _ ≤ ∑ e ∈ N, |f e| * b := sum_le_sum (fun e he => by
      rw [coefficientL1_smul]
      exact mul_le_mul_of_nonneg_left (hy e he) (abs_nonneg _))
    _ = b*(∑ e ∈ N, |f e|) := by rw [← sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsubset hb
  have hZcost : coefficientL1 (Z f) ≤ 457*coefficientL1 f :=
    hsum_bound z 457 (by norm_num) (fun e he => (hz e he).2.1)
  have hxcost : coefficientL1 (x f) ≤ 9*coefficientL1 f := hsum_bound H 9 (by norm_num)
    (fun e he => by
      obtain ⟨a,q,hq,hlen,hEq⟩ := hH e he
      rw [hEq]
      exact corrected_cycle_norm_le C q hq hlen e₀)
  have hresCost : coefficientL1 (f-x f) ≤ 10*coefficientL1 f := by
    linarith only [coefficientL1_sub_le f (x f),hxcost]
  obtain ⟨hr,hrcost,hrinc⟩ := hcertR (f-x f) hSupp hEven hMass
  refine ⟨S.add_mem hZ hr,?_,?_⟩
  · linarith only [coefficientL1_add_le (Z f) (R (f-x f)),hZcost,hrcost,hresCost]
  · rw [map_add,hZinc,hrinc]
    abel

theorem ordinary_arithmetic_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) (f : Sym2 V → ℤ)
    (hf : OrdinaryArithmetic C.graph f) :
    ∃ z ∈ ordinaryCoefficientSubmodule C.graph,
      coefficientL1 z ≤ 607*coefficientL1 f ∧ signedTriangleIncidence z = f := by
  obtain ⟨Q,hQ,_⟩ := fixed_ordinary_arithmetic_certificate C hdegree hspace e₀
  exact ⟨Q f,hQ f hf⟩

end
end DLP.Round15

#print axioms DLP.Round15.ordinary_arithmetic_certificate
#print axioms DLP.Round15.fixed_ordinary_arithmetic_certificate
