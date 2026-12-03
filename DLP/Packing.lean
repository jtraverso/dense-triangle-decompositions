module

public import DLP.TypedEncoding
public import RequestProject.TypedTriangle.NativeWeightedPacking
public import RequestProject.TypedTriangle.Monitor

@[expose] public section

/-!
# Packings of arbitrary prescribed triangles with signed statistics

The existing weighted matching theorem is applied through the exact encoding in
`TypedEncoding`.  Only a diffuse fractional seed and a graph minimum-degree
bound are used.  No lattice, hinge, or labelled common-neighbour hypothesis is
assumed.  The selected packing controls all signed tests and every leftover
degree simultaneously.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DLP.Packing

open Finset Classical TypedTriangle

variable {V : Type*} [Fintype V]

/-- The actual graph edges left uncovered by a family of prescribed triangles. -/
def residualEdges (C : Complex V) (P : Finset (Finset V)) : Finset (Sym2 V) :=
  TypedTriangle.edges (TypedEncoding.host C) \ P.biUnion TypedTriangle.triEdges

def starWeight (v : V) (t : Finset V) : ℝ := if v ∈ t then 1 else 0

theorem encoded_nbrs (C : Complex V) (v : V) :
    TypedTriangle.nbrsIn (TypedTriangle.edges (TypedEncoding.host C)) v = C.nbrs v := by
  ext w
  simp only [TypedTriangle.nbrsIn, TypedTriangle.edges, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_univ, and_true, true_and, Complex.mem_nbrs,
    TypedEncoding.host, SimpleGraph.mem_edgeSet]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.ne.symm, h⟩

/-- Exact edge loads imply the exact vertex-star identity. -/
theorem star_mass_identity (C : Complex V) (B : ℝ) (μ : Finset V → ℝ)
    (hμ : IsDiffuseSeed (TypedEncoding.host C) (TypedEncoding.types C) B μ) (v : V) :
    2 * (∑ t ∈ C.faces, μ t * starWeight v t) = C.degree v := by
  have hload : ∀ e ∈ TypedTriangle.edges (TypedEncoding.host C),
      TypedTriangle.bdry (TypedEncoding.host C) (TypedEncoding.types C) μ e = 1 := by
    intro e he
    exact hμ.bdry_eq_one (Finset.mem_filter.mp he).2
  have h := TypedTriangle.seed_star_sum hload v
  simpa only [TypedTriangle.triAt, Finset.sum_filter, starWeight, mul_ite,
    mul_one, mul_zero, TypedEncoding.allowed_eq, encoded_nbrs, Complex.degree] using h

theorem star_mass_bounds (C : Complex V) (B : ℝ) (μ : Finset V → ℝ)
    (hμ : IsDiffuseSeed (TypedEncoding.host C) (TypedEncoding.types C) B μ)
    (hdegree : ∀ v, (3 / 4 : ℝ) * C.order ≤ C.degree v) (v : V) :
    (3 / 8 : ℝ) * C.order ≤ (∑ t ∈ C.faces, μ t * starWeight v t) ∧
      (∑ t ∈ C.faces, μ t * starWeight v t) ≤ C.order / 2 := by
  have hs := star_mass_identity C B μ hμ v
  have hl := hdegree v
  have hu : C.degree v ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast Finset.card_le_univ (C.nbrs v)
  constructor <;> linarith

/-- Counting incidences with vertices gives total seed mass of quadratic size. -/
theorem total_mass_bounds (C : Complex V) (B : ℝ) (μ : Finset V → ℝ)
    (hμ : IsDiffuseSeed (TypedEncoding.host C) (TypedEncoding.types C) B μ)
    (hdegree : ∀ v, (3 / 4 : ℝ) * C.order ≤ C.degree v) :
    C.order ^ 2 / 8 ≤ (∑ t ∈ C.faces, μ t) ∧
      (∑ t ∈ C.faces, μ t) ≤ C.order ^ 2 := by
  have hstar (t : Finset V) (ht : t ∈ C.faces) :
      (∑ v : V, starWeight v t) = 3 := by
    have hc := (C.face_valid t ht).card_eq
    simp [starWeight, ← Finset.sum_filter, hc]
  have hsum : (∑ v : V, ∑ t ∈ C.faces, μ t * starWeight v t) =
      3 * (∑ t ∈ C.faces, μ t) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.mul_sum, hstar t ht]
    ring
  have hlo := Finset.sum_le_sum (s := (univ : Finset V))
    (fun v _ => (star_mass_bounds C B μ hμ hdegree v).1)
  have hhi := Finset.sum_le_sum (s := (univ : Finset V))
    (fun v _ => (star_mass_bounds C B μ hμ hdegree v).2)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlo hhi
  rw [hsum] at hlo hhi
  have hn : (Fintype.card V : ℝ) = C.order := rfl
  rw [hn] at hlo hhi
  constructor <;> nlinarith [sq_nonneg C.order]

/-- In a simple edge set, incident-edge count equals neighbour count. -/
theorem incident_card_eq_nbrs (E : Finset (Sym2 V)) (v : V)
    (hE : ∀ e ∈ E, ¬e.IsDiag) :
    (E.filter (fun e => v ∈ e)).card = (TypedTriangle.nbrsIn E v).card := by
  symm
  apply Finset.card_bij (fun w _ => s(v, w))
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp⟩
  · intro w _ w' _ he
    rcases Sym2.eq_iff.mp he with ⟨_, hh⟩ | ⟨h₁, h₂⟩
    · exact hh
    · exact h₂.trans h₁
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    have hd := hE e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hd
      have hv' : v = a ∨ v = b := by simpa using hv
      rcases hv' with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, he⟩, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩,
            by simpa only [Sym2.eq_swap] using he⟩, Sym2.eq_swap⟩

/-- Star tests control the actual uncovered graph, by exact finite counting. -/
theorem residual_degree_of_star_tests (C : Complex V) (B ε : ℝ)
    (μ : Finset V → ℝ)
    (hμ : IsDiffuseSeed (TypedEncoding.host C) (TypedEncoding.types C) B μ)
    (hε : 0 ≤ ε) (P : Finset (Finset V))
    (hP : TypedTriangle.IsPacking (TypedEncoding.host C) (TypedEncoding.types C) P)
    (hstar : ∀ v,
      |(∑ t ∈ P, starWeight v t) - (∑ t ∈ C.faces, μ t * starWeight v t)| ≤
        ε * (∑ t ∈ C.faces, μ t * starWeight v t)) :
    ∀ v, (((residualEdges C P).filter (fun e => v ∈ e)).card : ℝ) ≤ ε * C.order := by
  intro v
  let E := TypedTriangle.edges (TypedEncoding.host C)
  have hPE : P.biUnion TypedTriangle.triEdges ⊆ E := by
    intro e he
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact TypedTriangle.triEdges_subset_edges (hP.1 t ht) het
  have hsub : TypedTriangle.nbrsIn (P.biUnion TypedTriangle.triEdges) v ⊆
      TypedTriangle.nbrsIn E v := by
    intro w hw
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hw).1, hPE (Finset.mem_filter.mp hw).2⟩
  have hd : TypedTriangle.nbrsIn (residualEdges C P) v =
      TypedTriangle.nbrsIn E v \ TypedTriangle.nbrsIn (P.biUnion TypedTriangle.triEdges) v := by
    ext w
    simp only [TypedTriangle.nbrsIn, residualEdges, E, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hloop : ∀ e ∈ residualEdges C P, ¬e.IsDiag := by
    intro e he
    exact C.graph.not_isDiag_of_mem_edgeSet
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  rw [incident_card_eq_nbrs _ v hloop, hd, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]
  have hc := TypedTriangle.packing_star_count hP v
  have hcR : ((TypedTriangle.nbrsIn (P.biUnion TypedTriangle.triEdges) v).card : ℝ) =
      2 * (∑ t ∈ P, starWeight v t) := by
    rw [← hc]
    push_cast
    simp [starWeight, Finset.sum_filter]
  have hs := star_mass_identity C B μ hμ v
  have hbound : C.degree v ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast Finset.card_le_univ (C.nbrs v)
  have herr := (neg_le_abs _).trans (hstar v)
  have hmul := mul_le_mul_of_nonneg_left hbound hε
  rw [hcR]
  rw [show TypedTriangle.nbrsIn E v = C.nbrs v from encoded_nbrs C v]
  change C.degree v - 2 * (∑ t ∈ P, starWeight v t) ≤ ε * C.order
  nlinarith

/-- One packing controls polynomially many signed triangle statistics and all
uncovered vertex degrees.  The prescribed face family is completely arbitrary.
The only inputs beyond a diffuse exact seed are a positive minimum degree and
bounded test functions. -/
theorem signed_packing_of_diffuse_weights (B η : ℝ) (q : ℕ)
    (hB : 0 < B) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V]
      (C : Complex V) (μ : Finset V → ℝ), n₀ ≤ Fintype.card V →
      (∀ t ∈ C.faces, 1 / (B * Fintype.card V) ≤ μ t ∧
        μ t ≤ B / Fintype.card V) →
      (∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1) →
      (∀ v, (3 / 4 : ℝ) * C.order ≤ C.degree v) →
      ∀ (κ : Type) [Fintype κ] (w : κ → Finset V → ℝ),
      (Fintype.card κ : ℝ) ≤ C.order ^ q →
      (∀ k t, t ∈ C.faces → |w k t| ≤ 1) →
      ∃ P : Finset (Finset V), P ⊆ C.faces ∧
        (P : Set (Finset V)).PairwiseDisjoint TypedTriangle.triEdges ∧
        (∀ v, (((residualEdges C P).filter (fun e => v ∈ e)).card : ℝ) ≤
          η * C.order) ∧
        ∀ k, |(∑ t ∈ P, w k t) - (∑ t ∈ C.faces, μ t * w k t)| ≤
          η * C.order ^ 2 := by
  obtain ⟨nP, hPack⟩ := TypedTriangle.NativeNibble.weighted_packing_of_diffuse_seed
    B (1 / 4) (η / 5) (q + 2) hB (by norm_num) (by positivity)
  refine ⟨max 6 nP, ?_⟩
  intro V _ C μ hn hbound hload hdegree κ _ w hwcard hw
  have hn6 : (6 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 6 nP).trans hn
  have hn0 : 0 ≤ C.order := C.order_nonneg
  have hn1 : 1 ≤ C.order := by linarith
  have hnpos : 0 < C.order := by linarith
  have hμ := TypedEncoding.seed_of_weights C B μ hbound hload
  have hμ0 : ∀ t ∈ C.faces, 0 ≤ μ t := by
    intro t ht
    exact (by positivity : (0 : ℝ) ≤ 1 / (B * C.order)).trans (hbound t ht).1
  let M : ℝ := ∑ t ∈ C.faces, μ t
  have hMbounds : C.order ^ 2 / 8 ≤ M ∧ M ≤ C.order ^ 2 :=
    total_mass_bounds C B μ hμ hdegree
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun t ht => hμ0 t ht)
  let J : (κ ⊕ (V ⊕ Unit)) → Finset V → ℝ := fun k t => match k with
    | Sum.inl j => (w j t + 2) / 3
    | Sum.inr (Sum.inl v) => starWeight v t
    | Sum.inr (Sum.inr _) => 1
  have hshift : ∀ k t, t ∈ C.faces →
      (1 / 3 : ℝ) ≤ J (Sum.inl k) t ∧ J (Sum.inl k) t ≤ 1 := by
    intro k t ht
    have hh := abs_le.mp (hw k t ht)
    dsimp [J]
    constructor <;> linarith
  have hJ : ∀ k t, IsAllowed (TypedEncoding.host C) (TypedEncoding.types C) t →
      0 ≤ J k t ∧ J k t ≤ 1 := by
    intro k t ht
    have ht' := (TypedEncoding.isAllowed_iff C t).mp ht
    rcases k with k | (v | z)
    · have hh := hshift k t ht'
      exact ⟨by linarith [hh.1], hh.2⟩
    · dsimp [J, starWeight]
      split_ifs <;> norm_num
    · simp [J]
  have hpow1 : (1 : ℝ) ≤ C.order ^ q := one_le_pow₀ hn1
  have hpow : C.order ^ q + C.order + 1 ≤ C.order ^ (q + 2) := by
    have hp : 0 ≤ C.order ^ q := pow_nonneg hn0 _
    calc
      C.order ^ q + C.order + 1 ≤ C.order ^ q * (C.order + 2) := by nlinarith
      _ ≤ C.order ^ q * C.order ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith
      _ = C.order ^ (q + 2) := by rw [pow_add]
  have hcount : (Fintype.card (κ ⊕ (V ⊕ Unit)) : ℝ) ≤ C.order ^ (q + 2) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    change (Fintype.card κ : ℝ) + (C.order + 1) ≤ _
    linarith
  have hmass : ∀ k,
      (1 / 4 : ℝ) * C.order ≤ ∑ t ∈ C.faces, μ t * J k t := by
    intro k
    have hnquad : 6 * C.order ≤ C.order ^ 2 := by nlinarith
    rcases k with k | (v | z)
    · have hlow := Finset.sum_le_sum (s := C.faces) (fun t ht =>
        mul_le_mul_of_nonneg_left (hshift k t ht).1 (hμ0 t ht))
      have hsum : (∑ t ∈ C.faces, μ t * (1 / 3)) = M / 3 := by
        simp only [M, mul_one_div, Finset.sum_div]
      rw [hsum] at hlow
      nlinarith [hMbounds.1]
    · have hs := (star_mass_bounds C B μ hμ hdegree v).1
      change (1 / 4 : ℝ) * C.order ≤ ∑ t ∈ C.faces, μ t * starWeight v t
      linarith
    · simpa [J, M] using (show (1 / 4 : ℝ) * C.order ≤ M by nlinarith [hMbounds.1])
  obtain ⟨P, hPsub, hP, hTests⟩ := hPack
    (TypedEncoding.host C) (TypedEncoding.types C) μ ((le_max_right 6 nP).trans hn) hμ
    (κ ⊕ (V ⊕ Unit)) J hcount hJ
    (by simpa only [TypedEncoding.allowed_eq, Complex.order] using hmass)
  have hTests' : ∀ k,
      |(∑ t ∈ P, J k t) - (∑ t ∈ C.faces, μ t * J k t)| ≤
        (η / 5) * (∑ t ∈ C.faces, μ t * J k t) := by
    simpa only [TypedEncoding.allowed_eq] using hTests
  have hSparse := residual_degree_of_star_tests C B (η / 5) μ hμ
    (show 0 ≤ η / 5 by positivity) P hP (fun v => by
      simpa only [J, TypedEncoding.allowed_eq] using hTests' (Sum.inr (Sum.inl v)))
  refine ⟨P, by simpa only [TypedEncoding.allowed_eq] using hPsub, hP.2, ?_, ?_⟩
  · intro v
    have hh := hSparse v
    change (((residualEdges C P).filter (fun e => v ∈ e)).card : ℝ) ≤
      (η / 5) * C.order at hh
    exact hh.trans (by nlinarith)
  · intro k
    have hconst : |(P.card : ℝ) - M| ≤ (η / 5) * M := by
      simpa [J, M] using hTests' (Sum.inr (Sum.inr ()))
    have hshiftcap : (∑ t ∈ C.faces, μ t * J (Sum.inl k) t) ≤ M := by
      apply Finset.sum_le_sum
      intro t ht
      exact (mul_le_mul_of_nonneg_left (hshift k t ht).2 (hμ0 t ht)).trans_eq
        (mul_one (μ t))
    have hshiftError :
        |(∑ t ∈ P, J (Sum.inl k) t) - (∑ t ∈ C.faces, μ t * J (Sum.inl k) t)| ≤
          (η / 5) * M :=
      (hTests' (Sum.inl k)).trans
        (mul_le_mul_of_nonneg_left hshiftcap (by positivity))
    have hpoint : ∀ t, w k t = 3 * J (Sum.inl k) t - 2 := by
      intro t
      dsimp [J]
      ring
    have hpacked : (∑ t ∈ P, w k t) =
        3 * (∑ t ∈ P, J (Sum.inl k) t) - 2 * (P.card : ℝ) := by
      simp_rw [hpoint]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
      ring
    have hseed : (∑ t ∈ C.faces, μ t * w k t) =
        3 * (∑ t ∈ C.faces, μ t * J (Sum.inl k) t) - 2 * M := by
      simp_rw [hpoint, mul_sub]
      rw [Finset.sum_sub_distrib]
      dsimp [M]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro t _ <;> ring
    have hMcap := mul_le_mul_of_nonneg_left hMbounds.2 hη.le
    rw [hpacked, hseed]
    apply abs_le.mpr
    have h0 := abs_le.mp hconst
    have h1 := abs_le.mp hshiftError
    constructor <;> nlinarith

#print axioms signed_packing_of_diffuse_weights

end DLP.Packing
