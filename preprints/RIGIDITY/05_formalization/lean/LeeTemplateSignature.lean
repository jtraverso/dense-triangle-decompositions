import LeeEqualityAssembly

namespace DLP.PaperC

open Finset SimpleGraph SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

/-- A zero vertex has four block labels. A positive vertex has one of
three colors, an internal label and a positive-partner label. -/
abbrev LeeTemplateSignature (t : ℕ) :=
  (Fin t × Fin t × Fin t × Fin t) ⊕ (Fin 3 × Fin t × Fin t)

theorem card_leeTemplateSignature (t : ℕ) :
    Fintype.card (LeeTemplateSignature t) = t^4 + 3*t^2 := by
  simp only [LeeTemplateSignature, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_threeBlockSignature : Fintype.card (LeeTemplateSignature 3) = 108 := by
  norm_num [card_leeTemplateSignature]

theorem card_fourBlockSignature : Fintype.card (LeeTemplateSignature 4) = 304 := by
  norm_num [card_leeTemplateSignature]

namespace LeeTemplateSignature

variable {t : ℕ}

def colour : LeeTemplateSignature t → Fin 4
  | .inl _ => 0
  | .inr (i, _, _) => i.succ

def side : LeeTemplateSignature t → Fin 4 → Fin t
  | .inl (a, b, c, d), j =>
      if j = 0 then a else if j = 1 then b else if j = 2 then c else d
  | .inr (i, a, b), j => if i.succ = j ∨ j = 0 then a else b

def graph : SimpleGraph (LeeTemplateSignature t) where
  Adj x y := side x (colour y) ≠ side y (colour x)
  symm.symm _ _ := Ne.symm
  loopless.irrefl _ h := h rfl

def Permitted (x y z : LeeTemplateSignature t) : Prop :=
  graph.Adj x y ∧ graph.Adj x z ∧ graph.Adj y z ∧
    color (colour x) + color (colour y) + color (colour z) ≠ 0

end LeeTemplateSignature

namespace LeeBlockLabels

variable {V : Type} {t : ℕ} (L : LeeBlockLabels V t)

def templateSignature (u : V) : LeeTemplateSignature t :=
  if L.colour u = 0 then
    .inl (L.internal u, L.partner 1 u, L.partner 2 u, L.partner 3 u)
  else .inr ((0 : Fin 3).predAbove (L.colour u), L.internal u, L.positive u)

theorem templateSignature_colour (u : V) : (L.templateSignature u).colour = L.colour u := by
  by_cases h : L.colour u = 0 <;> simp [templateSignature, LeeTemplateSignature.colour, h]

theorem templateSignature_side (u : V) (j : Fin 4) :
    (L.templateSignature u).side j = L.side u j := by
  by_cases h : L.colour u = 0
  · fin_cases j <;> simp [templateSignature, LeeTemplateSignature.side, side, h]
  · by_cases hj : L.colour u = j <;> by_cases hz : j = 0 <;>
      simp [templateSignature, LeeTemplateSignature.side, side, h, hj, hz]

theorem adj_iff_templateSignature (u v : V) :
    L.graph.Adj u v ↔
      LeeTemplateSignature.graph.Adj (L.templateSignature u) (L.templateSignature v) := by
  change (L.side u (L.colour v) ≠ L.side v (L.colour u)) ↔
    (L.templateSignature u).side (L.templateSignature v).colour ≠
      (L.templateSignature v).side (L.templateSignature u).colour
  simp only [templateSignature_colour, templateSignature_side]

theorem same_templateSignature_not_adj {u v : V} (h : L.templateSignature u = L.templateSignature v) :
    ¬ L.graph.Adj u v := by
  simpa [h] using L.adj_iff_templateSignature u v

theorem mem_face_iff_templateSignature [Fintype V] (u v z : V) :
    {u,v,z} ∈ L.complex.faces ↔
      LeeTemplateSignature.Permitted (L.templateSignature u) (L.templateSignature v)
        (L.templateSignature z) := by
  rw [L.mem_complex_faces, is3Clique_triple_iff]
  simp only [LeeTemplateSignature.Permitted, templateSignature_colour, ← L.adj_iff_templateSignature]
  constructor
  · rintro ⟨⟨huv,huz,hvz⟩, hsum⟩
    exact ⟨huv,huz,hvz, by simpa [sum_insert, huv.ne, huz.ne, hvz.ne, add_assoc] using hsum⟩
  · rintro ⟨huv,huz,hvz,hsum⟩
    exact ⟨⟨huv,huz,hvz⟩, by simpa [sum_insert, huv.ne, huz.ne, hvz.ne, add_assoc] using hsum⟩

end LeeBlockLabels

#print axioms card_leeTemplateSignature
#print axioms card_threeBlockSignature
#print axioms card_fourBlockSignature
#print axioms LeeBlockLabels.adj_iff_templateSignature
#print axioms LeeBlockLabels.mem_face_iff_templateSignature

end

end DLP.PaperC
