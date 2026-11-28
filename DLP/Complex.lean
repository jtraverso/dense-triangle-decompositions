module

public import Mathlib

@[expose] public section

/-!
# Two-dimensional complexes and red neighbourhoods

The faces are an arbitrary prescribed family of graph triangles.  In particular,
no argument below replaces that family by all triangles of the one-skeleton.
-/

open Finset

noncomputable section

namespace DLP

structure Complex (V : Type*) where
  graph : SimpleGraph V
  faces : Finset (Finset V)
  face_valid : ∀ T ∈ faces, graph.IsNClique 3 T

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Complex

def order (C : Complex V) : ℝ := Fintype.card V

lemma order_nonneg (C : Complex V) : 0 ≤ C.order := Nat.cast_nonneg _

lemma order_pos (C : Complex V) (u : V) : 0 < C.order := by
  have h : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  unfold order
  exact_mod_cast h

def Tri (C : Complex V) (u v w : V) : Prop := {u, v, w} ∈ C.faces

lemma tri_swap_left (C : Complex V) (u v w : V) :
    C.Tri u v w ↔ C.Tri v u w := by
  simp [Tri, Finset.insert_comm]

lemma tri_swap_right (C : Complex V) (u v w : V) :
    C.Tri u v w ↔ C.Tri u w v := by
  simp [Tri, Finset.pair_comm]

lemma tri_adj (C : Complex V) {u v w : V} (h : C.Tri u v w) :
    C.graph.Adj u v ∧ C.graph.Adj u w ∧ C.graph.Adj v w := by
  have hv := C.face_valid {u, v, w} h
  exact SimpleGraph.is3Clique_triple_iff.mp hv

lemma tri_ne (C : Complex V) {u v w : V} (h : C.Tri u v w) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  exact ⟨(C.tri_adj h).1.ne, (C.tri_adj h).2.1.ne, (C.tri_adj h).2.2.ne⟩

def nbrs (C : Complex V) (u : V) : Finset V := by
  classical
  exact univ.filter (C.graph.Adj u)

def degree (C : Complex V) (u : V) : ℝ := (C.nbrs u).card

def common (C : Complex V) (u v : V) : Finset V := C.nbrs u ∩ C.nbrs v

def link (C : Complex V) (u v : V) : Finset V := by
  classical
  exact univ.filter (C.Tri u v)

def missing (C : Complex V) (u v : V) : Finset V := C.common u v \ C.link u v

@[simp] lemma mem_nbrs (C : Complex V) {u w : V} :
    w ∈ C.nbrs u ↔ C.graph.Adj u w := by
  classical
  simp [nbrs]

@[simp] lemma mem_common (C : Complex V) {u v w : V} :
    w ∈ C.common u v ↔ C.graph.Adj u w ∧ C.graph.Adj v w := by
  simp [common]

@[simp] lemma mem_link (C : Complex V) {u v w : V} :
    w ∈ C.link u v ↔ C.Tri u v w := by
  classical
  simp [link]

lemma link_comm (C : Complex V) (u v : V) : C.link u v = C.link v u := by
  ext w
  simp [C.tri_swap_left u v w]

lemma common_comm (C : Complex V) (u v : V) : C.common u v = C.common v u := by
  simp [common, Finset.inter_comm]

lemma link_subset_common (C : Complex V) (u v : V) : C.link u v ⊆ C.common u v := by
  intro w hw
  exact C.mem_common.mpr ⟨(C.tri_adj (C.mem_link.mp hw)).2.1,
    (C.tri_adj (C.mem_link.mp hw)).2.2⟩

lemma missing_card_add_link (C : Complex V) (u v : V) :
    (C.missing u v).card + (C.link u v).card = (C.common u v).card := by
  exact Finset.card_sdiff_add_card_eq_card (C.link_subset_common u v)

def Covered (C : Complex V) (φ : Sym2 V → ℝ) : Prop :=
  ∀ u v w, C.Tri u v w → 0 ≤ φ s(u, v) + φ s(u, w) + φ s(v, w)

def redNbrs (C : Complex V) (φ : Sym2 V → ℝ) (u : V) : Finset V := by
  classical
  exact (C.nbrs u).filter (fun v => φ s(u, v) < 0)

def redDegree (C : Complex V) (φ : Sym2 V → ℝ) (u : V) : ℝ :=
  (C.redNbrs φ u).card

@[simp] lemma mem_redNbrs (C : Complex V) (φ : Sym2 V → ℝ) {u v : V} :
    v ∈ C.redNbrs φ u ↔ C.graph.Adj u v ∧ φ s(u, v) < 0 := by
  classical
  simp [redNbrs]

lemma redNbrs_subset_nbrs (C : Complex V) (φ : Sym2 V → ℝ) (u : V) :
    C.redNbrs φ u ⊆ C.nbrs u := by
  classical
  exact Finset.filter_subset _ _

lemma redDegree_nonneg (C : Complex V) (φ : Sym2 V → ℝ) (u : V) :
    0 ≤ C.redDegree φ u := by
  exact Nat.cast_nonneg _

lemma redDegree_pos (C : Complex V) (φ : Sym2 V → ℝ) {u v : V}
    (huv : C.graph.Adj u v) (hφ : φ s(u, v) < 0) : 0 < C.redDegree φ u := by
  have h := Finset.card_pos.mpr ⟨v, C.mem_redNbrs φ |>.mpr ⟨huv, hφ⟩⟩
  unfold redDegree
  exact_mod_cast h

lemma redDegree_lt_order (C : Complex V) (φ : Sym2 V → ℝ) (u : V) :
    C.redDegree φ u < C.order := by
  have hsub : C.redNbrs φ u ⊂ (univ : Finset V) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hu : u ∈ C.redNbrs φ u := by rw [heq]; simp
    exact C.graph.irrefl (C.mem_redNbrs φ |>.mp hu).1
  have h := Finset.card_lt_card hsub
  simp only [Finset.card_univ] at h
  unfold redDegree order
  exact_mod_cast h

/-- Both density hypotheses are local.  This is equivalent to the usual
minimum-degree and maximum-missing-codegree hypotheses on a nonempty graph. -/
structure Dense (C : Complex V) (d₁ d₂ : ℝ) : Prop where
  degree : ∀ u, (1 - d₁) * C.order ≤ C.degree u
  missing : ∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ d₂ * C.order

def redLeft (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : Finset V :=
  C.link u v ∩ C.redNbrs φ u

def blueBoth (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : Finset V :=
  C.link u v \ (C.redNbrs φ u ∪ C.redNbrs φ v)

@[simp] lemma mem_redLeft (C : Complex V) (φ : Sym2 V → ℝ) {u v w : V} :
    w ∈ C.redLeft φ u v ↔ C.Tri u v w ∧ φ s(u, w) < 0 := by
  constructor
  · intro h
    exact ⟨C.mem_link.mp (Finset.mem_inter.mp h).1,
      ((C.mem_redNbrs φ).mp (Finset.mem_inter.mp h).2).2⟩
  · intro h
    exact Finset.mem_inter.mpr ⟨C.mem_link.mpr h.1,
      (C.mem_redNbrs φ).mpr ⟨(C.tri_adj h.1).2.1, h.2⟩⟩

end Complex

end DLP
