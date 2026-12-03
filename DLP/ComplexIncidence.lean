module

public import DLP.Complex
public import DLP.Incidence

@[expose] public section

/-!
# Incidence matrices of complexes

Rows are directed graph edges and columns are the prescribed faces.  Every
column is nonempty, and the number of columns containing a given row is exactly
the cardinality of that edge's link.  Using both orientations of an edge repeats
the corresponding equation and does not change the fractional-cover condition.
-/

noncomputable section

namespace DLP.ComplexIncidence

open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edges of the one-skeleton. -/
abbrev Edge (C : Complex V) := {p : V × V // C.graph.Adj p.1 p.2}

/-- The actual prescribed faces, rather than all graph triangles. -/
abbrev Face (C : Complex V) := {t : Finset V // t ∈ C.faces}

noncomputable instance edgeFintype (C : Complex V) : Fintype (Edge C) :=
  Fintype.ofFinite _

noncomputable instance faceFintype (C : Complex V) : Fintype (Face C) :=
  Fintype.ofFinite _

def incidence (C : Complex V) (e : Edge C) (t : Face C) : Prop :=
  e.val.1 ∈ t.val ∧ e.val.2 ∈ t.val

theorem column_nonempty (C : Complex V) (t : Face C) :
    ∃ e : Edge C, incidence C e t := by
  obtain ⟨u, v, w, huv, _, _, ht⟩ :=
    SimpleGraph.is3Clique_iff.mp (C.face_valid t.val t.property)
  refine ⟨⟨(u, v), huv⟩, ?_⟩
  simp [incidence, ht]

/-- A prescribed face containing an edge is obtained by adjoining one link
vertex.  The edge endpoints are distinct because they are graph-adjacent. -/
theorem exists_third (C : Complex V) (e : Edge C) (t : Face C)
    (het : incidence C e t) :
    ∃ w : V, C.Tri e.val.1 e.val.2 w ∧ t.val = {e.val.1, e.val.2, w} := by
  have huv : e.val.1 ≠ e.val.2 := e.property.ne
  have hu : e.val.1 ∈ t.val := het.1
  have hv : e.val.2 ∈ t.val := het.2
  have hv' : e.val.2 ∈ t.val.erase e.val.1 := by
    simp [hv, huv.symm]
  have hcard : t.val.card = 3 := (C.face_valid t.val t.property).card_eq
  have hrem : ((t.val.erase e.val.1).erase e.val.2).card = 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
  have heq : insert e.val.1 (insert e.val.2
      ((t.val.erase e.val.1).erase e.val.2)) = t.val := by
    rw [Finset.insert_erase hv', Finset.insert_erase hu]
  rw [hw] at heq
  refine ⟨w, ?_, heq.symm⟩
  change {e.val.1, e.val.2, w} ∈ C.faces
  rw [heq]
  exact t.property

/-- Incidence degree is exactly allowed codegree. -/
theorem degree_eq_link_card (C : Complex V) (e : Edge C) :
    Incidence.degree (incidence C) e = (C.link e.val.1 e.val.2).card := by
  classical
  unfold Incidence.degree
  symm
  apply Finset.card_bij
    (fun w hw => (⟨{e.val.1, e.val.2, w}, C.mem_link.mp hw⟩ : Face C))
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [incidence]⟩
  · intro w hw z hz heq
    have hval : ({e.val.1, e.val.2, w} : Finset V) = {e.val.1, e.val.2, z} :=
      congrArg Subtype.val heq
    have hne := C.tri_ne (C.mem_link.mp hw)
    have hmem : w ∈ ({e.val.1, e.val.2, z} : Finset V) := by
      rw [← hval]
      simp
    simpa [hne.2.1.symm, hne.2.2.symm] using hmem
  · intro t ht
    have hinc : incidence C e t := (Finset.mem_filter.mp ht).2
    obtain ⟨w, hw, heq⟩ := exists_third C e t hinc
    refine ⟨w, C.mem_link.mpr hw, ?_⟩
    exact Subtype.ext heq.symm

theorem degree_le_card (C : Complex V) (e : Edge C) :
    Incidence.degree (incidence C) e ≤ Fintype.card V := by
  rw [degree_eq_link_card]
  exact Finset.card_le_univ _

theorem degree_le_order (C : Complex V) (e : Edge C) :
    (Incidence.degree (incidence C) e : ℝ) ≤ C.order := by
  unfold Complex.order
  exact_mod_cast degree_le_card C e

/-- Converting subtype-indexed weights to the usual sum over prescribed faces. -/
theorem load_eq_sum_faces (C : Complex V) (w : Finset V → ℝ) (e : Edge C) :
    Incidence.load (incidence C) (fun t => w t.val) e =
      ∑ t ∈ C.faces.filter (fun t => e.val.1 ∈ t ∧ e.val.2 ∈ t), w t := by
  unfold Incidence.load incidence
  rw [Finset.sum_filter]
  calc
    _ = ∑ t : Face C, if e.val.1 ∈ t.val ∧ e.val.2 ∈ t.val then w t.val else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : e.val.1 ∈ t.val ∧ e.val.2 ∈ t.val <;> simp [h]
    _ = _ := (Finset.sum_subtype C.faces (fun _ => Iff.rfl)
      (fun t => if e.val.1 ∈ t ∧ e.val.2 ∈ t then w t else 0)).symm

/-- Extend a function on the prescribed faces by zero. -/
def extendWeight (C : Complex V) (w : Face C → ℝ) (t : Finset V) : ℝ :=
  if h : t ∈ C.faces then w ⟨t, h⟩ else 0

@[simp] theorem extendWeight_face (C : Complex V) (w : Face C → ℝ) (t : Face C) :
    extendWeight C w t.val = w t := by
  simp [extendWeight, t.property]

theorem load_eq_sum_faces_extend (C : Complex V) (w : Face C → ℝ) (e : Edge C) :
    Incidence.load (incidence C) w e =
      ∑ t ∈ C.faces.filter (fun t => e.val.1 ∈ t ∧ e.val.2 ∈ t),
        extendWeight C w t := by
  simpa using load_eq_sum_faces C (extendWeight C w) e

end DLP.ComplexIncidence
