module

public import PhysicalLeeDefect
public import PairDefect

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

private def leeClassVertices (c : V → Fin 4) (i : Fin 4) : Finset V :=
  univ.filter (fun v => c v = i)

private theorem leeClassVertices_card (c : V → Fin 4) (i : Fin 4) :
    (leeClassVertices c i).card = Fintype.card {v : V // c v = i} := by
  let e : {v : V // v ∈ leeClassVertices c i} ≃ {v : V // c v = i} :=
    Equiv.subtypeEquivRight (fun v => by simp [leeClassVertices])
  simpa using Fintype.card_congr e

def leeMissingCount (C : Complex V) (c : V → Fin 4) (u : V) (k : Fin 4) : ℕ :=
  (leeClassVertices c k \ C.nbrs u).card

theorem sum_leeMissingCount (C : Complex V) (c : V → Fin 4) (u : V) :
    (∑ k, leeMissingCount C c u k) = Fintype.card V - (C.nbrs u).card := by
  let S := (univ : Finset V) \ C.nbrs u
  calc
    _ = ∑ k : Fin 4, (S.filter (fun w => c w = k)).card := by
      refine sum_congr rfl (fun k _ => ?_)
      unfold leeMissingCount leeClassVertices
      congr 1
      ext w
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, S]
      tauto
    _ = S.card := by simpa using sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin 4)) c
    _ = _ := by simp [S, card_sdiff_of_subset (subset_univ _)]

def leeMissingMean (C : Complex V) (c : V → Fin 4) (i k : Fin 4) : ℚ :=
  (∑ u : {v : V // c v = i}, (leeMissingCount C c u.val k : ℚ)) /
    Fintype.card {v : V // c v = i}

def leeEdgeDefect (C : Complex V) (c : V → Fin 4) (M : ℕ) (u v : V) : ℚ :=
  let k := leeCompletion (c u) (c v)
  (leeMissingCount C c u k : ℚ) + leeMissingCount C c v k -
    ((Fintype.card {w : V // c w = k} : ℚ) - M)

private theorem missing_in_class_le (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (u : V) (D : ℕ) (hu : Fintype.card V - (C.nbrs u).card ≤ D) :
    (univ.filter (fun v : {w : V // c w = i} => ¬C.graph.Adj u v.val)).card ≤ D := by
  let e : {w : V // c w = i} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hs :
      (univ.filter (fun v : {w : V // c w = i} => ¬C.graph.Adj u v.val)).map e ⊆
        univ \ C.nbrs u := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun hadj => (mem_filter.mp hw).2 (C.mem_nbrs.mp hadj)⟩
  have h := card_le_card hs
  rw [card_map, card_sdiff_of_subset (subset_univ _), card_univ] at h
  exact h.trans hu

theorem leeEdgeDefect_nonneg (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, SlackTransfer.LeeFamily.color (c w)) ≠ 0)
    (u v : V) (M : ℕ) (hM : (C.missing u v).card ≤ M) :
    0 ≤ leeEdgeDefect C c M u v := by
  let k := leeCompletion (c u) (c v)
  let K := leeClassVertices c k
  have h := physical_lee_completion_defect C c hface u v M hM
  change leeMissingCount C c u k + leeMissingCount C c v k + M =
    K.card + ((K \ C.nbrs u) ∩ (K \ C.nbrs v)).card +
      (C.missing u v \ K).card + (M - (C.missing u v).card) at h
  have hu : K.card ≤ leeMissingCount C c u k + leeMissingCount C c v k + M := by omega
  have hc : K.card = Fintype.card {w : V // c w = k} := leeClassVertices_card c k
  rw [hc] at hu
  have hr : (Fintype.card {w : V // c w = k} : ℚ) ≤
      (leeMissingCount C c u k : ℚ) + leeMissingCount C c v k + M := by exact_mod_cast hu
  unfold leeEdgeDefect
  change 0 ≤ (leeMissingCount C c u k : ℚ) + leeMissingCount C c v k -
    ((Fintype.card {w : V // c w = k} : ℚ) - M)
  linarith

/-- Instantiates lower-bounded transport on one ordered color pair
of the original graph, including a pair of equal colors. -/
theorem physical_lee_pair_defect_bound (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, SlackTransfer.LeeFamily.color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i})
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (i j : Fin 4) :
    let a (k : Fin 4) : ℚ := Fintype.card {v : V // c v = k}
    2 * (∑ u : {v : V // c v = i}, ∑ v : {v : V // c v = j},
      if C.graph.Adj u.val v.val then leeEdgeDefect C c M u.val v.val else 0) ≤
      3 * a i * a j * leePairDeficit (leeMissingMean C c) a M i j := by
  intro a
  let I := {u : V // c u = i}
  let J := {v : V // c v = j}
  let k := leeCompletion i j
  let R (u : I) (v : J) := C.graph.Adj u.val v.val
  let x (u : I) : ℚ := leeMissingCount C c u.val k
  let y (v : J) : ℚ := leeMissingCount C c v.val k
  let t := a k - (M : ℚ)
  have hi : 4 * D ≤ Fintype.card I := (Nat.le_succ _).trans (hclass i).le
  have hj : 4 * D ≤ Fintype.card J := (Nat.le_succ _).trans (hclass j).le
  have hrow (u : I) : (univ.filter (fun v : J => ¬R u v)).card ≤ D :=
    missing_in_class_le C c j u.val D (hD u.val)
  have hcol (v : J) : (univ.filter (fun u : I => ¬R u v)).card ≤ D := by
    have h : (univ.filter (fun u : I => ¬R u v)) =
        univ.filter (fun u : I => ¬C.graph.Adj v.val u.val) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, R, C.graph.adj_comm]
    rw [h]
    exact missing_in_class_le C c i v.val D (hD v.val)
  have hdef (u : I) (v : J) : x u + y v - t = leeEdgeDefect C c M u.val v.val := by
    simp only [leeEdgeDefect, u.property, v.property, k, x, y, t, a]
  have hp := dense_relation_pair_defect R D hi hj hrow hcol x y t (fun u v huv => by
    rw [hdef]
    exact leeEdgeDefect_nonneg C c hface u.val v.val M (hM _ _ huv))
  have hsum (l : Fin 4) :
      a l * leeMissingMean C c l k = ∑ u : {v : V // c v = l}, (leeMissingCount C c u.val k : ℚ) := by
    have hpos : (0 : ℚ) < Fintype.card {v : V // c v = l} := by
      exact_mod_cast (show 0 < Fintype.card {v : V // c v = l} from (by omega : 0 < 4 * D + 1).trans (hclass l))
    unfold leeMissingMean
    dsimp [a]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
  calc
    _ ≤ (3 * a j) * (∑ u : I, x u) + (3 * a i) * (∑ v : J, y v) -
        a i * (3 * a j) * t := by
      simpa only [hdef, R] using hp
    _ = _ := by
      change (3 * a j) * (∑ u : {v : V // c v = i}, (leeMissingCount C c u.val k : ℚ)) +
          (3 * a i) * (∑ v : {v : V // c v = j}, (leeMissingCount C c v.val k : ℚ)) -
          a i * (3 * a j) * t = _
      rw [← hsum i, ← hsum j]
      unfold leePairDeficit
      change _ = 3 * a i * a j * (leeMissingMean C c i k + leeMissingMean C c j k - t)
      ring

#print axioms physical_lee_pair_defect_bound

end
end DLP.PaperC
