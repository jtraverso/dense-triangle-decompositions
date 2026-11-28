/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.ComplexIncidence
public import DLP.Diffuse

@[expose] public section

/-! # Exact loss of allowed codegree under a restriction of the face family -/

noncomputable section

open Finset Classical

namespace DLP.ComplexIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Delete faces while retaining the entire one-skeleton. -/
def restrict (C : Complex V) (S : Finset (Face C)) : Complex V where
  graph := C.graph
  faces := S.image Subtype.val
  face_valid := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact C.face_valid s.val s.property

@[simp] lemma restrict_graph (C : Complex V) (S : Finset (Face C)) :
    (restrict C S).graph = C.graph := rfl

@[simp] lemma restrict_order (C : Complex V) (S : Finset (Face C)) :
    (restrict C S).order = C.order := rfl

@[simp] lemma restrict_degree (C : Complex V) (S : Finset (Face C)) (u : V) :
    (restrict C S).degree u = C.degree u := rfl

lemma restrict_faces_subset (C : Complex V) (S : Finset (Face C)) :
    (restrict C S).faces ⊆ C.faces := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
  exact s.property

@[simp] lemma mem_restrict_face (C : Complex V) (S : Finset (Face C)) (t : Face C) :
    t.val ∈ (restrict C S).faces ↔ t ∈ S := by
  change t.val ∈ S.image Subtype.val ↔ _
  constructor
  · rintro ht
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp ht
    have : s = t := Subtype.ext heq
    simpa [this] using hs
  · intro ht
    exact Finset.mem_image.mpr ⟨t, ht, rfl⟩

lemma restrict_link_subset (C : Complex V) (S : Finset (Face C)) (u v : V) :
    (restrict C S).link u v ⊆ C.link u v := by
  intro w hw
  apply C.mem_link.mpr
  exact restrict_faces_subset C S ((restrict C S).mem_link.mp hw)

/-- The number of lost link vertices is precisely the number of deleted incident faces. -/
theorem link_difference_card (C : Complex V) (S : Finset (Face C)) (e : Edge C) :
    (C.link e.val.1 e.val.2 \ (restrict C S).link e.val.1 e.val.2).card =
      Diffuse.deletedCount (incidence C) S e := by
  classical
  have hdel : Diffuse.deletedCount (incidence C) S e =
      (univ.filter (fun t : Face C => incidence C e t ∧ t ∉ S)).card := by
    unfold Diffuse.deletedCount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdel]
  apply Finset.card_bij
    (fun w hw => (⟨{e.val.1, e.val.2, w},
      C.mem_link.mp (Finset.mem_sdiff.mp hw).1⟩ : Face C))
  · intro w hw
    have hnot := (Finset.mem_sdiff.mp hw).2
    have hnotS : (⟨{e.val.1, e.val.2, w},
        C.mem_link.mp (Finset.mem_sdiff.mp hw).1⟩ : Face C) ∉ S := by
      intro ht
      apply hnot
      apply (restrict C S).mem_link.mpr
      exact (mem_restrict_face C S _).2 ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp [incidence], hnotS⟩⟩
  · intro w hw z hz heq
    have hval : ({e.val.1, e.val.2, w} : Finset V) = {e.val.1, e.val.2, z} :=
      congrArg Subtype.val heq
    have hne := C.tri_ne (C.mem_link.mp (Finset.mem_sdiff.mp hw).1)
    have hmem : w ∈ ({e.val.1, e.val.2, z} : Finset V) := by rw [← hval]; simp
    simpa [hne.2.1.symm, hne.2.2.symm] using hmem
  · intro t ht
    have hpair := (Finset.mem_filter.mp ht).2
    obtain ⟨w, hw, heq⟩ := exists_third C e t hpair.1
    have hnot : w ∉ (restrict C S).link e.val.1 e.val.2 := by
      intro hwr
      apply hpair.2
      apply (mem_restrict_face C S t).1
      rw [heq]
      exact (restrict C S).mem_link.mp hwr
    refine ⟨w, Finset.mem_sdiff.mpr ⟨C.mem_link.mpr hw, hnot⟩, ?_⟩
    exact Subtype.ext heq.symm

theorem missing_card_le (C : Complex V) (S : Finset (Face C)) (e : Edge C) :
    ((restrict C S).missing e.val.1 e.val.2).card ≤
      (C.missing e.val.1 e.val.2).card + Diffuse.deletedCount (incidence C) S e := by
  have hsub : (restrict C S).missing e.val.1 e.val.2 ⊆
      C.missing e.val.1 e.val.2 ∪
        (C.link e.val.1 e.val.2 \ (restrict C S).link e.val.1 e.val.2) := by
    intro w hw
    obtain ⟨hcommon, hnot⟩ := Finset.mem_sdiff.mp hw
    have hcommon' : w ∈ C.common e.val.1 e.val.2 := hcommon
    by_cases hl : w ∈ C.link e.val.1 e.val.2
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl, hnot⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcommon', hl⟩)
  calc
    _ ≤ (C.missing e.val.1 e.val.2 ∪
        (C.link e.val.1 e.val.2 \ (restrict C S).link e.val.1 e.val.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (C.missing e.val.1 e.val.2).card +
        (C.link e.val.1 e.val.2 \ (restrict C S).link e.val.1 e.val.2).card :=
      Finset.card_union_le _ _
    _ = _ := by rw [link_difference_card]

/-- A per-edge deletion budget adds exactly that budget to the missing-codegree parameter. -/
theorem dense_restrict (C : Complex V) {d₁ d₂ r : ℝ} (hd : C.Dense d₁ d₂)
    (S : Finset (Face C))
    (hS : ∀ e, (Diffuse.deletedCount (incidence C) S e : ℝ) ≤ r * C.order) :
    (restrict C S).Dense d₁ (d₂ + r) := by
  constructor
  · intro u
    exact hd.degree u
  · intro u v huv
    let e : Edge C := ⟨(u, v), huv⟩
    have hcard := missing_card_le C S e
    have hcard' : (((restrict C S).missing u v).card : ℝ) ≤
        (C.missing u v).card + (Diffuse.deletedCount (incidence C) S e : ℝ) := by
      exact_mod_cast hcard
    have hm := hd.missing u v huv
    have hdels := hS e
    change (((restrict C S).missing u v).card : ℝ) ≤ (d₂ + r) * C.order
    nlinarith

/-- Extending a supported restricted weight does not change any edge load. -/
lemma load_restrict_weights (C : Complex V) (S : Finset (Face C))
    (w : Finset V → ℝ) (hw : ∀ t, t ∉ (restrict C S).faces → w t = 0)
    (e : Edge C) :
    Incidence.load (incidence C) (fun t => w t.val) e =
      ∑ t ∈ (restrict C S).faces.filter (fun t => e.val.1 ∈ t ∧ e.val.2 ∈ t), w t := by
  rw [load_eq_sum_faces]
  symm
  apply Finset.sum_subset
  · intro t ht
    have h := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨restrict_faces_subset C S h.1, h.2⟩
  · intro t ht hnot
    apply hw
    intro htr
    exact hnot (Finset.mem_filter.mpr ⟨htr, (Finset.mem_filter.mp ht).2⟩)

end DLP.ComplexIncidence
