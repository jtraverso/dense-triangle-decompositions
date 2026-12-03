module

public import DLP.Main

@[expose] public section

/-! Statements of Delcourt–Lesgourgues–Postle, arXiv:2611.28360v1,
in the existing finite complex model. `Complex.edgeSum` counts both orientations. -/

noncomputable section
namespace DLP.Published
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def Fractional (C : Complex V) : Prop :=
  ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
    ∀ u v, C.graph.Adj u v → ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = 1

private theorem column_nonneg (C : Complex V) (φ : Sym2 V → ℝ)
    (hφ : C.Covered φ) {t : Finset V} (ht : t ∈ C.faces) :
    0 ≤ ∑ p : V × V, if C.graph.Adj p.1 p.2 ∧ p.1 ∈ t ∧ p.2 ∈ t
      then φ s(p.1, p.2) else 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp (C.face_valid t ht)
  have hc := hφ a b c ht
  rw [Fintype.sum_prod_type]
  have hrow (u : V) :
      (∑ v, if C.graph.Adj u v ∧ u ∈ ({a, b, c} : Finset V) ∧
        v ∈ ({a, b, c} : Finset V) then φ s(u, v) else 0) =
      if u ∈ ({a, b, c} : Finset V) then
        ∑ v ∈ ({a, b, c} : Finset V), if C.graph.Adj u v then φ s(u, v) else 0
      else 0 := by
    by_cases hu : u ∈ ({a, b, c} : Finset V)
    · simp only [hu, if_true, true_and]
      rw [← sum_filter, ← sum_filter]
      congr 1
      ext v
      simp [and_comm]
    · simp [hu]
  simp only [hrow]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab.ne, hac.ne]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc.ne]
  simp only [sum_insert ha, sum_insert hb, sum_singleton]
  simp only [hab, hab.symm, hac, hac.symm, hbc, hbc.symm, SimpleGraph.irrefl, if_true, if_false,
    zero_add, add_zero]
  rw [show s(b, a) = s(a, b) from Sym2.eq_swap,
    show s(c, a) = s(a, c) from Sym2.eq_swap, show s(c, b) = s(b, c) from Sym2.eq_swap]
  linarith

/-- The pairing of a nonnegative unit cover with a covered edge weighting is nonnegative. -/
theorem covered_value_nonneg (C : Complex V) (hC : Fractional C)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) : 0 ≤ C.edgeSum φ := by
  obtain ⟨w, hw, _, hload⟩ := hC
  let term (t : Finset V) (p : V × V) :=
    if C.graph.Adj p.1 p.2 ∧ p.1 ∈ t ∧ p.2 ∈ t then φ s(p.1, p.2) else 0
  have hsum : C.edgeSum φ = ∑ p : V × V, ∑ t ∈ C.faces, w t * term t p := by
    unfold Complex.edgeSum
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases huv : C.graph.Adj u v
    · simp only [term, huv, true_and, if_true, mul_ite, mul_zero, ← sum_filter]
      rw [← sum_mul, hload u v huv, one_mul]
    · simp [term, huv]
  rw [hsum, sum_comm]
  simp only [← mul_sum]
  exact sum_nonneg fun t ht => mul_nonneg (hw t) (column_nonneg C φ hφ ht)

/-- Lemma 2.2 of DLP. -/
theorem farkas_iff (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Sym2 V → ℝ, C.Covered φ ∧ C.edgeSum φ < 0 := by
  constructor
  · intro h
    by_contra hnot
    apply h
    refine Complex.weights_of_absolute_dual C 0 ?_ (fun _ => 1) (by simp)
    intro φ hφ
    simpa using le_of_not_gt (fun hlt => hnot ⟨φ, hφ, hlt⟩)
  · rintro ⟨φ, hφ, hneg⟩ h
    exact (not_lt_of_ge (covered_value_nonneg C h φ hφ)) hneg

/-- Proposition 2.3 of DLP. The perturbation controls the ordered-pair sum. -/
theorem perturb (C : Complex V) (φ : Sym2 V → ℝ) (hφ : C.Covered φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Sym2 V → ℝ, C.Covered ψ ∧ (∀ e, φ e ≤ ψ e) ∧
      (∀ e, ψ e ≠ 0) ∧ Function.Injective ψ ∧
      C.edgeSum φ ≤ C.edgeSum ψ ∧ C.edgeSum ψ ≤ C.edgeSum φ + ε := by
  let eqv := Fintype.equivFin (Sym2 V)
  let c (e : Sym2 V) : ℝ := (eqv e : ℕ) + 1
  have cpos (e) : 0 < c e := by dsimp [c]; positivity
  have cinj : Function.Injective c := by
    intro e f h
    simp only [c, add_left_inj, Nat.cast_inj] at h
    exact eqv.injective (Fin.ext h)
  let K := C.edgeSum c
  have hK : 0 ≤ K := by
    unfold K Complex.edgeSum
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => by
      split_ifs
      · exact (cpos _).le
      · exact le_rfl
  let bad : Set ℝ := Set.range (fun e => -φ e / c e) ∪
    Set.range (fun p : Sym2 V × Sym2 V => (φ p.2 - φ p.1) / (c p.1 - c p.2))
  have hb : bad.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hden : 0 < K + 1 := by linarith
  obtain ⟨t, ⟨ht, ht'⟩, htbad⟩ := ((Set.Ioo_infinite (div_pos hε hden)).sdiff hb).nonempty
  let ψ (e : Sym2 V) := φ e + t * c e
  have hle (e) : φ e ≤ ψ e := le_add_of_nonneg_right (mul_nonneg ht.le (cpos e).le)
  refine ⟨ψ, ?_, hle, ?_, ?_, C.edgeSum_mono φ ψ (fun u v _ => hle s(u, v)), ?_⟩
  · intro a b c htface
    linarith [hφ a b c htface, hle s(a, b), hle s(a, c), hle s(b, c)]
  · intro e he
    apply htbad
    refine Or.inl ⟨e, ?_⟩
    apply (div_eq_iff (cpos e).ne').mpr
    dsimp [ψ] at he
    linarith
  · intro e f he
    by_contra hne
    apply htbad
    refine Or.inr ⟨(e, f), ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr (fun h => hne (cinj h)))).mpr
    dsimp [ψ] at he
    linarith
  · change C.edgeSum (fun e => φ e + t * c e) ≤ C.edgeSum φ + ε
    rw [C.edgeSum_add, C.edgeSum_mul]
    have hbound := (lt_div_iff₀ hden).mp ht'
    change C.edgeSum φ + t * K ≤ C.edgeSum φ + ε
    linarith

/-- Lemma 2.4 of DLP. -/
theorem farkas_untied_iff (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Sym2 V → ℝ, C.Covered φ ∧ (∀ e, φ e ≠ 0) ∧
      Function.Injective φ ∧ C.edgeSum φ < 0 := by
  rw [farkas_iff C]
  constructor
  · rintro ⟨φ, hφ, hneg⟩
    obtain ⟨ψ, hψ, _, hn, hi, _, hupper⟩ := perturb C φ hφ (ε := -C.edgeSum φ / 2) (by linarith)
    exact ⟨ψ, hψ, hn, hi, by linarith⟩
  · rintro ⟨φ, hφ, _, _, hneg⟩
    exact ⟨φ, hφ, hneg⟩

end DLP.Published

#print axioms DLP.Published.farkas_iff
#print axioms DLP.Published.perturb
#print axioms DLP.Published.farkas_untied_iff
