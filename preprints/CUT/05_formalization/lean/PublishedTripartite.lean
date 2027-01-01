module

public import PublishedThreshold

@[expose] public section

/-! The equitable tripartite obstruction in Proposition 4.2 of DLP v1. -/

noncomputable section
namespace DLP.Published.Tripartite
open Finset Classical

abbrev Vertex (a : Fin 3 → ℕ) := (i : Fin 3) × Fin (a i)

def complex (a : Fin 3 → ℕ) : Complex (Vertex a) where
  graph := ⊤
  faces := ((⊤ : SimpleGraph (Vertex a)).cliqueFinset 3).filter fun T =>
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u.1 = v.1
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

def colorWeight (i j : Fin 3) : ℝ := if i = j then 2 else -1

def weight (a : Fin 3 → ℕ) : Sym2 (Vertex a) → ℝ := Sym2.lift
  ⟨fun u v => colorWeight u.1 v.1, fun u v => by simp [colorWeight, eq_comm]⟩

private theorem card_vertices (a : Fin 3 → ℕ) :
    Fintype.card (Vertex a) = a 0 + a 1 + a 2 := by
  rw [Fintype.card_sigma]
  simp [Fin.sum_univ_three, Fintype.card_fin]

private theorem fiber_card (a : Fin 3 → ℕ) (i : Fin 3) :
    (univ.filter fun u : Vertex a => u.1 = i).card = a i := by
  rw [card_filter, Fintype.sum_sigma]
  have h (j : Fin 3) : (∑ _ : Fin (a j), if j = i then (1 : ℕ) else 0) =
      if j = i then a j else 0 := by split_ifs <;> simp
  simp_rw [h]
  simp

private theorem tri_iff {a : Fin 3 → ℕ} {u v w : Vertex a} : (complex a).Tri u v w ↔
    (u ≠ v ∧ u ≠ w ∧ v ≠ w) ∧ (u.1 = v.1 ∨ u.1 = w.1 ∨ v.1 = w.1) := by
  change {u, v, w} ∈ ((⊤ : SimpleGraph (Vertex a)).cliqueFinset 3).filter
    (fun T => ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x.1 = y.1) ↔ _
  rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  simp only [SimpleGraph.top_adj, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, x, (rfl | rfl | rfl), y, (rfl | rfl | rfl), hy, he⟩ <;> grind
  · rintro ⟨⟨huv, huw, hvw⟩, huv' | huw' | hvw'⟩
    · exact ⟨⟨huv, huw, hvw⟩, u, Or.inl rfl, v, Or.inr (Or.inl rfl), huv, huv'⟩
    · exact ⟨⟨huv, huw, hvw⟩, u, Or.inl rfl, w, Or.inr (Or.inr rfl), huw, huw'⟩
    · exact ⟨⟨huv, huw, hvw⟩, v, Or.inr (Or.inl rfl), w, Or.inr (Or.inr rfl), hvw, hvw'⟩

private theorem colorWeight_triangle (i j k : Fin 3)
    (h : i = j ∨ i = k ∨ j = k) : 0 ≤ colorWeight i j + colorWeight i k + colorWeight j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [colorWeight] at *

theorem covered (a : Fin 3 → ℕ) : (complex a).Covered (weight a) := by
  intro u v w ht
  simpa only [weight, Sym2.lift_mk] using colorWeight_triangle u.1 v.1 w.1 (tri_iff.mp ht).2

/-- Exact ordered weight for arbitrary part sizes. -/
theorem edgeSum_exact (a : Fin 3 → ℕ) :
    (complex a).edgeSum (weight a) =
      ((a 0 : ℝ) - a 1)^2 + ((a 0 : ℝ) - a 2)^2 + ((a 1 : ℝ) - a 2)^2 -
        2 * (complex a).order := by
  have hrow (u : Vertex a) :
      (∑ v : Vertex a, if u ≠ v then colorWeight u.1 v.1 else 0) =
      (∑ v : Vertex a, colorWeight u.1 v.1) - 2 := by
    rw [← sum_filter, show univ.filter (fun v : Vertex a => u ≠ v) = univ.erase u by
      ext v; simp [ne_comm]]
    have h := sum_erase_add univ (fun v : Vertex a => colorWeight u.1 v.1) (mem_univ u)
    rw [show colorWeight u.1 u.1 = 2 by simp [colorWeight]] at h
    linarith
  have hrewrite : (complex a).edgeSum (weight a) =
      ∑ u : Vertex a, ∑ v : Vertex a, if u ≠ v then colorWeight u.1 v.1 else 0 := by
    unfold Complex.edgeSum
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : u ≠ v
    · have hadj : (complex a).graph.Adj u v := h
      simp [hadj, h, weight, Sym2.lift_mk]
    · have hadj : ¬ (complex a).graph.Adj u v := h
      simp [hadj, h]
  rw [hrewrite]
  simp only [hrow, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp_rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num [Complex.order, card_vertices, Fin.sum_univ_three, colorWeight]
  push_cast
  ring

/-- The correction for equitable part sizes when the order is not divisible by three. -/
theorem edgeSum_equitable (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1) :
    let r := Fintype.card (Vertex a) % 3
    (complex a).edgeSum (weight a) / 2 =
      -(complex a).order + (r : ℝ)*(3-(r : ℝ))/2 := by
  simp only [edgeSum_exact, card_vertices]
  have h01 := ha 0 1
  have h10 := ha 1 0
  have h02 := ha 0 2
  have h20 := ha 2 0
  have h12 := ha 1 2
  have h21 := ha 2 1
  have h1 : a 1 = a 0 ∨ a 1 = a 0+1 ∨ a 0 = a 1+1 := by omega
  have h2 : a 2 = a 0 ∨ a 2 = a 0+1 ∨ a 0 = a 2+1 := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals try (exfalso; omega)
  all_goals
    have hr : (a 0+a 1+a 2)%3 = 0 ∨
        (a 0+a 1+a 2)%3 = 1 ∨ (a 0+a 1+a 2)%3 = 2 := by omega
    rcases hr with hr | hr | hr
    all_goals try (exfalso; omega)
    all_goals
      rw [hr]
      norm_num
      first
      | have hh1 : (a 1 : ℝ) = a 0 := by exact_mod_cast h1
        rw [hh1]
      | have hh1 : (a 1 : ℝ) = a 0+1 := by exact_mod_cast h1
        rw [hh1]
      | have hh1 : (a 1 : ℝ) = (a 0 : ℝ)-1 := by
          have hh : (a 0 : ℝ) = a 1+1 := by exact_mod_cast h1
          linarith
        rw [hh1]
      first
      | have hh2 : (a 2 : ℝ) = a 0 := by exact_mod_cast h2
        rw [hh2]
      | have hh2 : (a 2 : ℝ) = a 0+1 := by exact_mod_cast h2
        rw [hh2]
      | have hh2 : (a 2 : ℝ) = (a 0 : ℝ)-1 := by
          have hh : (a 0 : ℝ) = a 2+1 := by exact_mod_cast h2
          linarith
        rw [hh2]
      ring

theorem negative (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1)
    (hn : 5 ≤ Fintype.card (Vertex a)) : (complex a).edgeSum (weight a) < 0 := by
  have hsq (i j : Fin 3) : ((a i : ℝ) - a j)^2 ≤ 1 := by
    have hij : (a i : ℝ) ≤ a j + 1 := by exact_mod_cast ha i j
    have hji : (a j : ℝ) ≤ a i + 1 := by exact_mod_cast ha j i
    have hprod := mul_nonneg (show 0 ≤ (1 : ℝ) - ((a i : ℝ) - a j) by linarith)
      (show 0 ≤ (1 : ℝ) + ((a i : ℝ) - a j) by linarith)
    nlinarith
  have hn' : (5 : ℝ) ≤ (complex a).order := by unfold Complex.order; exact_mod_cast hn
  rw [edgeSum_exact]
  linarith [hsq 0 1, hsq 0 2, hsq 1 2]

private theorem missing_small (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1)
    (u v : Vertex a) (huv : u ≠ v) :
    3 * ((complex a).missing u v).card ≤ Fintype.card (Vertex a) + 2 := by
  by_cases he : u.1 = v.1
  · suffices h : (complex a).missing u v = ∅ by simp [h]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hc, hl⟩ := mem_sdiff.mp hw
    obtain ⟨huw, hvw⟩ := (complex a).mem_common.mp hc
    exact hl ((complex a).mem_link.mpr (tri_iff.mpr ⟨⟨huv, huw, hvw⟩, Or.inl he⟩))
  · have hne : u.1.val ≠ v.1.val := fun h => he (Fin.ext h)
    let i : Fin 3 := ⟨3 - u.1.val - v.1.val, by omega⟩
    have hsub : (complex a).missing u v ⊆ univ.filter (fun w : Vertex a => w.1 = i) := by
      intro w hw
      obtain ⟨hc, hl⟩ := mem_sdiff.mp hw
      obtain ⟨huw, hvw⟩ := (complex a).mem_common.mp hc
      have hno : ¬ (u.1 = v.1 ∨ u.1 = w.1 ∨ v.1 = w.1) := fun h =>
        hl ((complex a).mem_link.mpr (tri_iff.mpr ⟨⟨huv, huw, hvw⟩, h⟩))
      have hwu : u.1.val ≠ w.1.val := fun h => hno (Or.inr (Or.inl (Fin.ext h)))
      have hwv : v.1.val ≠ w.1.val := fun h => hno (Or.inr (Or.inr (Fin.ext h)))
      exact mem_filter.mpr ⟨mem_univ _, Fin.ext (by dsimp [i]; omega)⟩
    have hcard := card_le_card hsub
    rw [fiber_card] at hcard
    have hpart (j : Fin 3) : 3 * a j ≤ Fintype.card (Vertex a) + 2 := by
      rw [card_vertices]
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl
      · have h₁ := ha 0 1
        have h₂ := ha 0 2
        omega
      · have h₀ := ha 1 0
        have h₂ := ha 1 2
        omega
      · have h₀ := ha 2 0
        have h₁ := ha 2 1
        omega
    exact (Nat.mul_le_mul_left 3 hcard).trans (hpart i)

/-- Proposition 4.2, for every equitable partition, including all remainders modulo three. -/
theorem proposition_4_2 (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1)
    (hn : 5 ≤ Fintype.card (Vertex a)) : ¬ Fractional (complex a) ∧
    ∀ u v : Vertex a, u ≠ v →
      ((complex a).link u v).card ≥ 2 * (complex a).order / 3 - 8 / 3 := by
  refine ⟨(farkas_iff (complex a)).mpr ⟨weight a, covered a, negative a ha hn⟩, ?_⟩
  intro u v huv
  have he : (complex a).common u v = univ \ ({u, v} : Finset (Vertex a)) := by
    ext w
    simp [complex, ne_comm]
  have hc := card_sdiff_add_card_eq_card (subset_univ ({u, v} : Finset (Vertex a)))
  rw [← he, card_pair huv, card_univ] at hc
  have hc' : (((complex a).common u v).card : ℝ) + 2 = (complex a).order := by
    unfold Complex.order
    exact_mod_cast hc
  have hm : 3 * (((complex a).missing u v).card : ℝ) ≤ (complex a).order + 2 := by
    unfold Complex.order
    exact_mod_cast missing_small a ha u v huv
  have hml : (((complex a).missing u v).card : ℝ) + ((complex a).link u v).card =
      ((complex a).common u v).card := by exact_mod_cast (complex a).missing_card_add_link u v
  linarith

end DLP.Published.Tripartite

#print axioms DLP.Published.Tripartite.proposition_4_2

#print axioms DLP.Published.Tripartite.edgeSum_equitable
