module

public import DLP.LocalCounts
public import RequestProject.TypedTriangle.Basic

@[expose] public section

/-!
# Complete typed hosts with dense allowed links

The original label map is retained.  In particular, the common-neighbour
condition is proved inside every label class, not by assigning unique labels.
-/

open Finset
open scoped Classical

noncomputable section

namespace DLP.TypedHost

variable {V I : Type*} [Fintype V]

def complex (H : TypedTriangle.Host V I) (F : Set (Multiset I)) : Complex V where
  graph := H.G
  faces := TypedTriangle.allowed H F
  face_valid := by
    intro T hT
    have ht : TypedTriangle.IsAllowed H F T := (Finset.mem_filter.mp hT).2
    exact ⟨ht.2.1, ht.1⟩

@[simp] lemma mem_faces (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {T : Finset V} : T ∈ (complex H F).faces ↔ TypedTriangle.IsAllowed H F T := by
  simp [complex, TypedTriangle.allowed]

@[simp] lemma tri_iff (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (u v w : V) :
    (complex H F).Tri u v w ↔ TypedTriangle.IsAllowed H F {u, v, w} := by
  exact mem_faces H F

def labelClass (H : TypedTriangle.Host V I) (k : I) : Finset V :=
  univ.filter (fun v => H.lab v = k)

def ClassLower (H : TypedTriangle.Host V I) (ρ : ℝ) : Prop :=
  ∀ k, ρ * (Fintype.card V : ℝ) ≤ (labelClass H k).card

/-- The numerical allowed-codegree condition; the labels and allowed types
are arbitrary and the family includes exactly the triangles of those types. -/
def Codegree (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (ε : ℝ) : Prop :=
  ∀ u v, u ≠ v → (3 / 4 + ε) * (Fintype.card V : ℝ) ≤
    ((complex H F).link u v).card

lemma commonNbrs_eq_class_sdiff (H : TypedTriangle.Host V I)
    (hcomplete : H.G = ⊤) (k : I) (u v : V) :
    TypedTriangle.commonNbrs H k u v = labelClass H k \ {u, v} := by
  ext w
  simp [TypedTriangle.commonNbrs, labelClass, hcomplete, ne_comm,
    and_comm, and_left_comm, and_assoc]

lemma commonNbrs_card_lower (H : TypedTriangle.Host V I)
    (hcomplete : H.G = ⊤) (k : I) (u v : V) :
    ((labelClass H k).card : ℝ) - 2 ≤ (TypedTriangle.commonNbrs H k u v).card := by
  rw [commonNbrs_eq_class_sdiff H hcomplete]
  have h := DLP.card_sdiff_lower (labelClass H k) {u, v}
  have hpair : (({u, v} : Finset V).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_two (a := u) (b := v))
  linarith

/-- H3 with the genuine label classes.  The size condition is `ρ n ≥ 4`. -/
theorem commonNbrCond (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ρ α : ℝ} (hclasses : ClassLower H ρ)
    (hsize : 4 ≤ ρ * (Fintype.card V : ℝ)) (hα : α ≤ ρ / 2) :
    TypedTriangle.CommonNbrCond H F α := by
  intro u v huv k hk
  have hclass := hclasses k
  have hcommon := commonNbrs_card_lower H hcomplete k u v
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hα hn
  linarith

lemma complete_degree_add_one (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) (u : V) :
    (complex H F).degree u + 1 = (Fintype.card V : ℝ) := by
  have he : (complex H F).nbrs u = (univ : Finset V).erase u := by
    ext w
    simp [Complex.mem_nbrs, complex, hcomplete, ne_comm]
  have hc : ((univ : Finset V).erase u).card + 1 = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ u)
  unfold Complex.degree
  rw [he]
  exact_mod_cast hc

/-- A dense allowed-link condition on a complete host falls inside the DLP
two-parameter region at the fixed point `(1/200, 1/4)`. -/
theorem dense_fixed (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hsize : (200 : ℝ) ≤ Fintype.card V) :
    (complex H F).Dense (1 / 200) (1 / 4) := by
  constructor
  · intro u
    have hd := complete_degree_add_one H F hcomplete u
    change (1 - (1 / 200 : ℝ)) * (Fintype.card V : ℝ) ≤ _
    nlinarith
  · intro u v huv
    have hlink := hcodeg u v huv.ne
    have he := (complex H F).missing_card_add_link u v
    have he' : (((complex H F).missing u v).card : ℝ) +
        ((complex H F).link u v).card = ((complex H F).common u v).card := by
      exact_mod_cast he
    have hcommon : (((complex H F).common u v).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ ((complex H F).common u v)
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    change _ ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ)
    nlinarith

/-- The sum format used by DLP is definitionally the typed exact seed format
after excluding diagonal pairs. -/
theorem diffuseSeed_of_weights (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (C : ℝ) (μ : Finset V → ℝ)
    (hbounds : ∀ T ∈ (complex H F).faces,
      1 / (C * Fintype.card V) ≤ μ T ∧ μ T ≤ C / Fintype.card V)
    (hload : ∀ u v, (complex H F).graph.Adj u v →
      ∑ T ∈ (complex H F).faces with u ∈ T ∧ v ∈ T, μ T = 1) :
    TypedTriangle.IsDiffuseSeed H F C μ := by
  refine ⟨fun T hT => hbounds T ((mem_faces H F).mpr hT), ?_⟩
  intro e
  refine Sym2.inductionOn e (fun u v => ?_)
  intro huv
  have huv' : H.G.Adj u v := huv
  have hne : u ≠ v := huv'.ne
  simpa [complex, TypedTriangle.mem_triEdges, hne] using hload u v huv'

lemma card_inter_four_lower (A B C D : Finset V) :
    (A.card : ℝ) + B.card + C.card + D.card - 3 * (Fintype.card V : ℝ) ≤
      (((A ∩ B) ∩ (C ∩ D)).card : ℝ) := by
  have h₁ := DLP.card_inter_lower A B
  have h₂ := DLP.card_inter_lower C D
  have h₃ := DLP.card_inter_lower (A ∩ B) (C ∩ D)
  linarith

def firstChoices (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (u v a b : V) : Finset V :=
  ((complex H F).link v a ∩ (complex H F).link v b) \ {u, v, a, b}

def secondChoices (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (u v a b x : V) : Finset V :=
  (((complex H F).link u a ∩ (complex H F).link u b) ∩
    ((complex H F).link x a ∩ (complex H F).link x b)) \ {u, v, a, b, x}

lemma firstChoices_card_lower (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {ε : ℝ} (hcodeg : Codegree H F ε) {u v a b : V} (hva : v ≠ a) (hvb : v ≠ b) :
    (1 / 2 + 2 * ε) * (Fintype.card V : ℝ) - 4 ≤ (firstChoices H F u v a b).card := by
  have ha := hcodeg v a hva
  have hb := hcodeg v b hvb
  have hi := DLP.card_inter_lower ((complex H F).link v a) ((complex H F).link v b)
  have hs := DLP.card_sdiff_lower
    ((complex H F).link v a ∩ (complex H F).link v b) {u, v, a, b}
  have hr : (({u, v, a, b} : Finset V).card : ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_le_four (a := u) (b := v) (c := a) (d := b))
  unfold firstChoices
  nlinarith

lemma secondChoices_card_lower (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {ε : ℝ} (hcodeg : Codegree H F ε) {u v a b x : V}
    (hua : u ≠ a) (hub : u ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    4 * ε * (Fintype.card V : ℝ) - 5 ≤ (secondChoices H F u v a b x).card := by
  have ha := hcodeg u a hua
  have hb := hcodeg u b hub
  have hxa' := hcodeg x a hxa
  have hxb' := hcodeg x b hxb
  have hi := card_inter_four_lower ((complex H F).link u a) ((complex H F).link u b)
    ((complex H F).link x a) ((complex H F).link x b)
  have hs := DLP.card_sdiff_lower
    (((complex H F).link u a ∩ (complex H F).link u b) ∩
      ((complex H F).link x a ∩ (complex H F).link x b)) {u, v, a, b, x}
  have hr : (({u, v, a, b, x} : Finset V).card : ℝ) ≤ 5 := by
    exact_mod_cast (Finset.card_le_five (a := u) (b := v) (c := a) (d := b) (e := x))
  unfold secondChoices
  nlinarith

def choicePairs (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (u v a b : V) :
    Finset (V × V) :=
  (firstChoices H F u v a b).biUnion (fun x =>
    (secondChoices H F u v a b x).image (fun y => (x, y)))

@[simp] lemma mem_choicePairs (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {u v a b x y : V} : (x, y) ∈ choicePairs H F u v a b ↔
      x ∈ firstChoices H F u v a b ∧ y ∈ secondChoices H F u v a b x := by
  simp [choicePairs]

lemma choicePairs_card (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (u v a b : V) :
    (choicePairs H F u v a b).card =
      ∑ x ∈ firstChoices H F u v a b, (secondChoices H F u v a b x).card := by
  unfold choicePairs
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro x hx x' hx' hxx
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hp
    obtain ⟨y', hy', he'⟩ := Finset.mem_image.mp hp'
    exact hxx (Prod.mk.inj (he.trans he'.symm)).1

/-- At least `(ε/2)n²` ordered auxiliary choices, counted before passing to
edge sets.  The injectivity of that passage is handled by the hinge ledger. -/
theorem choicePairs_card_lower (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (16 : ℝ) ≤ Fintype.card V) (hεn : 5 ≤ 2 * ε * (Fintype.card V : ℝ))
    {u v a b : V} (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (ε / 2) * (Fintype.card V : ℝ)^2 ≤ (choicePairs H F u v a b).card := by
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hfirst := firstChoices_card_lower H F hcodeg hva hvb (u := u)
  have hfirst' : (Fintype.card V : ℝ) / 4 ≤ (firstChoices H F u v a b).card := by
    nlinarith
  have hsecond : ∀ x ∈ firstChoices H F u v a b,
      2 * ε * (Fintype.card V : ℝ) ≤ (secondChoices H F u v a b x).card := by
    intro x hx
    have hnot := (Finset.mem_sdiff.mp hx).2
    have hxa : x ≠ a := by intro h; apply hnot; simp [h]
    have hxb : x ≠ b := by intro h; apply hnot; simp [h]
    have h := secondChoices_card_lower H F hcodeg hua hub hxa hxb (v := v)
    linarith
  have hsum := Finset.sum_le_sum hsecond
  have hsum' : ((firstChoices H F u v a b).card : ℝ) *
      (2 * ε * (Fintype.card V : ℝ)) ≤ (choicePairs H F u v a b).card := by
    rw [choicePairs_card]
    norm_cast
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum] using hsum
  have hmul := mul_le_mul_of_nonneg_right hfirst'
    (show 0 ≤ 2 * ε * (Fintype.card V : ℝ) by positivity)
  nlinarith

end DLP.TypedHost
