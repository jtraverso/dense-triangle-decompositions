import LeeModelGeometry
import FiveLayerAverages
import BalancedLayers
import OrderedSeedGluing

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

namespace LeeBlockLabels

variable {V : Type} [Fintype V] {t r : ℕ} (L : LeeBlockLabels V t)

private abbrev Colour (i : Fin 4) := {v : V // L.colour v = i}

private theorem side_colour_fiber_card (h : L.Balanced r) (i j : Fin 4) (b : Fin t) :
    (univ.filter fun v : L.Colour i => L.side v.1 j = b).card = r := by
  let S := univ.filter fun v : V => L.colour v = i ∧ L.side v j = b
  calc
    _ = S.card := by
      refine card_bij' (fun v _ => v.1) (fun v hv => ⟨v,(mem_filter.mp hv).2.1⟩) ?_ ?_ ?_ ?_
      · exact fun v hv => mem_filter.mpr ⟨mem_univ _,v.property,(mem_filter.mp hv).2⟩
      · exact fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
    _ = r := L.side_card h i j b

omit [Fintype V] in
private theorem adj_colours {i j : Fin 4} (u : L.Colour i) (v : L.Colour j) :
    L.graph.Adj u.1 v.1 ↔ L.side u.1 j ≠ L.side v.1 i := by
  rw [L.adj_iff,u.property,v.property]

private def LocalWeightSupply (t : ℕ) (a : ℝ) : Prop :=
  ∀ μ ν ξ : Equiv.Perm (Fin t), ∃ w : Fin t → Fin t → Fin t → ℝ,
    (∀ x y z, ¬ (μ x ≠ y ∧ ν x ≠ z ∧ ξ y ≠ z) → w x y z = 0) ∧
    (∀ x y z, μ x ≠ y ∧ ν x ≠ z ∧ ξ y ≠ z → a ≤ w x y z ∧ w x y z ≤ 1) ∧
    (∀ x y, μ x ≠ y → ∑ z, w x y z = 1) ∧
    (∀ x z, ν x ≠ z → ∑ y, w x y z = 1) ∧
    (∀ y z, ξ y ≠ z → ∑ x, w x y z = 1)

private def colourEquiv : Fin 4 ≃ LeeColor :=
  Equiv.ofBijective color ⟨color_injective,by decide⟩

/-- Each physical color triple receives an ordered table with unit edge loads. -/
private theorem colour_role_weight (h : L.Balanced r) (hr : 0 < r)
    {a : ℝ} (hlocal : LocalWeightSupply t a) (i j k : Fin 4) :
    ∃ W : L.Colour i → L.Colour j → L.Colour k → ℝ,
      (∀ x y z, ¬ (L.graph.Adj x.1 y.1 ∧ L.graph.Adj x.1 z.1 ∧ L.graph.Adj y.1 z.1) →
        W x y z = 0) ∧
      (∀ x y z, L.graph.Adj x.1 y.1 ∧ L.graph.Adj x.1 z.1 ∧ L.graph.Adj y.1 z.1 →
        a / (r : ℝ) ≤ W x y z ∧ W x y z ≤ 1 / (r : ℝ)) ∧
      (∀ x y, L.graph.Adj x.1 y.1 → ∑ z, W x y z = 1) ∧
      (∀ x z, L.graph.Adj x.1 z.1 → ∑ y, W x y z = 1) ∧
      (∀ y z, L.graph.Adj y.1 z.1 → ∑ x, W x y z = 1) := by
  obtain ⟨lx,hx⟩ := existsBalancedLayerLabels
    (fun x : L.Colour i => L.side x.1 j) (fun x => L.side x.1 k) r
    (L.side_colour_fiber_card h i j) (L.side_colour_fiber_card h i k)
  obtain ⟨ly,hy⟩ := existsBalancedLayerLabels
    (fun y : L.Colour j => L.side y.1 i) (fun y => L.side y.1 k) r
    (L.side_colour_fiber_card h j i) (L.side_colour_fiber_card h j k)
  obtain ⟨lz,hz⟩ := existsBalancedLayerLabels
    (fun z : L.Colour k => L.side z.1 i) (fun z => L.side z.1 j) r
    (L.side_colour_fiber_card h k i) (L.side_colour_fiber_card h k j)
  have hweights (s u v : Fin r) :
      ∃ w : {x // lx x = s} → {y // ly y = u} → {z // lz z = v} → ℝ,
        (∀ x y z, ¬ (L.graph.Adj x.1.1 y.1.1 ∧ L.graph.Adj x.1.1 z.1.1 ∧
          L.graph.Adj y.1.1 z.1.1) → w x y z = 0) ∧
        (∀ x y z, L.graph.Adj x.1.1 y.1.1 ∧ L.graph.Adj x.1.1 z.1.1 ∧
          L.graph.Adj y.1.1 z.1.1 → a ≤ w x y z ∧ w x y z ≤ 1) ∧
        (∀ x y, L.graph.Adj x.1.1 y.1.1 → ∑ z, w x y z = 1) ∧
        (∀ x z, L.graph.Adj x.1.1 z.1.1 → ∑ y, w x y z = 1) ∧
        (∀ y z, L.graph.Adj y.1.1 z.1.1 → ∑ x, w x y z = 1) := by
    obtain ⟨ab,hab⟩ := layerMissingMatching _ _ (hx s).1 (hy u).1
    obtain ⟨ac,hac⟩ := layerMissingMatching _ _ (hx s).2 (hz v).1
    obtain ⟨bc,hbc⟩ := layerMissingMatching _ _ (hy u).2 (hz v).2
    let ex := Equiv.ofBijective _ (hx s).1
    obtain ⟨ey,ez,σ,hxy,hxz,hyz⟩ := normalizeLayerMatchings ex ab ac bc
    obtain ⟨w,hw0,hwb,hwlxy,hwlxz,hwlyz⟩ := hlocal (Equiv.refl _) (Equiv.refl _) σ
    have h1 (x : {x // lx x = s}) (y : {y // ly y = u}) :
        L.graph.Adj x.1.1 y.1.1 ↔ ex x ≠ ey y :=
      (L.adj_colours x.1 y.1).trans ((hab x y).trans (hxy x y)).not
    have h2 (x : {x // lx x = s}) (z : {z // lz z = v}) :
        L.graph.Adj x.1.1 z.1.1 ↔ ex x ≠ ez z :=
      (L.adj_colours x.1 z.1).trans ((hac x z).trans (hxz x z)).not
    have h3 (y : {y // ly y = u}) (z : {z // lz z = v}) :
        L.graph.Adj y.1.1 z.1.1 ↔ σ (ey y) ≠ ez z :=
      (L.adj_colours y.1 z.1).trans ((hbc y z).trans (hyz y z)).not
    refine ⟨fun x y z => w (ex x) (ey y) (ez z),?_,?_,?_,?_,?_⟩
    · intro x y z hh
      exact hw0 _ _ _ ((and_congr (h1 x y) (and_congr (h2 x z) (h3 y z))).not.mp hh)
    · intro x y z hh
      exact hwb _ _ _ ((and_congr (h1 x y) (and_congr (h2 x z) (h3 y z))).mp hh)
    · intro x y hh
      rw [Equiv.sum_comp ez (w (ex x) (ey y))]
      exact hwlxy _ _ ((h1 x y).mp hh)
    · intro x z hh
      rw [Equiv.sum_comp ey (fun y => w (ex x) y (ez z))]
      exact hwlxz _ _ ((h2 x z).mp hh)
    · intro y z hh
      rw [Equiv.sum_comp ex (fun x => w x (ey y) (ez z))]
      exact hwlyz _ _ ((h3 y z).mp hh)
  choose w hw0 hwb hwxy hwxz hwyz using hweights
  exact orderedRoleWeights_of_layers hr lx ly lz (fun x y => L.graph.Adj x.1 y.1)
    (fun x z => L.graph.Adj x.1 z.1) (fun y z => L.graph.Adj y.1 z.1) a 1
    w hw0 hwb hwxy hwxz hwyz

set_option maxHeartbeats 1400000 in
private theorem ordered_weights_of_model (h : L.Balanced r) (hr : 0 < r)
    {a : ℝ} (hlocal : LocalWeightSupply t a) :
    ∃ W : LeeOrderedWeights L.graph.Adj (color ∘ L.colour),
      ∀ x y z, LeeFace L.graph.Adj (color ∘ L.colour) x y z →
        a / (r : ℝ) ≤ W.weight x y z ∧ W.weight x y z ≤ 1 / (r : ℝ) := by
  choose T hT0 hTb hTxy hTxz hTyz using L.colour_role_weight h hr hlocal
  let w (x y z : V) :=
    if color (L.colour x)+color (L.colour y)+color (L.colour z) ≠ 0 then
      T (L.colour x) (L.colour y) (L.colour z) ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
    else 0
  have hzero (x y z : V) (hbad : ¬ LeeFace L.graph.Adj (color ∘ L.colour) x y z) :
      w x y z = 0 := by
    unfold w
    split_ifs with hs
    · exact hT0 _ _ _ _ _ _ (fun h => hbad ⟨h.1,h.2.1,h.2.2,hs⟩)
    · rfl
  have hlast (x y : V) (i : Fin 4) (hxy : L.graph.Adj x y)
      (hi : color (L.colour x)+color (L.colour y)+color i ≠ 0) :
      (∑ z ∈ univ.filter (fun z => L.colour z = i), w x y z) = 1 := by
    rw [sum_subtype (p := fun z : V => L.colour z = i) _ (fun z => by simp)]
    rw [← hTxy (L.colour x) (L.colour y) i ⟨x,rfl⟩ ⟨y,rfl⟩ hxy]
    apply sum_congr rfl
    rintro ⟨z,hz⟩ _
    subst i
    exact ite_eq_left hi
  have houter (x z : V) (i : Fin 4) (hxz : L.graph.Adj x z)
      (hi : color (L.colour x)+color (L.colour z)+color i ≠ 0) :
      (∑ y ∈ univ.filter (fun y => L.colour y = i), w x y z) = 1 := by
    rw [sum_subtype (p := fun y : V => L.colour y = i) _ (fun y => by simp)]
    rw [← hTxz (L.colour x) i (L.colour z) ⟨x,rfl⟩ ⟨z,rfl⟩ hxz]
    apply sum_congr rfl
    rintro ⟨y,hy⟩ _
    subst i
    exact ite_eq_left (by simpa only [add_right_comm] using hi)
  have hfirst (y z : V) (i : Fin 4) (hyz : L.graph.Adj y z)
      (hi : color (L.colour y)+color (L.colour z)+color i ≠ 0) :
      (∑ x ∈ univ.filter (fun x => L.colour x = i), w x y z) = 1 := by
    rw [sum_subtype (p := fun x : V => L.colour x = i) _ (fun x => by simp)]
    rw [← hTyz i (L.colour y) (L.colour z) ⟨y,rfl⟩ ⟨z,rfl⟩ hyz]
    apply sum_congr rfl
    rintro ⟨x,hx⟩ _
    subst i
    exact ite_eq_left (by simpa only [add_comm,add_left_comm,add_assoc] using hi)
  have hfiber (i : LeeColor) (f : V → ℝ) :
      (∑ z ∈ univ.filter (fun z => (color ∘ L.colour) z = i), f z) =
        ∑ z ∈ univ.filter (fun z => L.colour z = colourEquiv.symm i), f z := by
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    change colourEquiv (L.colour z) = i ↔ L.colour z = colourEquiv.symm i
    exact colourEquiv.eq_symm_apply.symm
  refine ⟨⟨w,hzero,?_,?_,?_⟩,?_⟩
  · intro x y i hxy hϕ
    rw [hfiber]
    exact hlast x y (colourEquiv.symm i) hxy (by
      change color (L.colour x)+color (L.colour y)+colourEquiv (colourEquiv.symm i) ≠ 0
      simpa using hϕ)
  · intro x z i hxz hϕ
    rw [hfiber]
    exact houter x z (colourEquiv.symm i) hxz (by
      change color (L.colour x)+color (L.colour z)+colourEquiv (colourEquiv.symm i) ≠ 0
      simpa using hϕ)
  · intro y z i hyz hϕ
    rw [hfiber]
    exact hfirst y z (colourEquiv.symm i) hyz (by
      change color (L.colour y)+color (L.colour z)+colourEquiv (colourEquiv.symm i) ≠ 0
      simpa using hϕ)
  · intro x y z hLee
    change a / (r : ℝ) ≤ w x y z ∧ w x y z ≤ 1 / (r : ℝ)
    have hcol : color (L.colour x) + color (L.colour y) + color (L.colour z) ≠ 0 := hLee.2.2.2
    simp only [w,ite_eq_left hcol]
    exact hTb (L.colour x) (L.colour y) (L.colour z) ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
      ⟨hLee.1,hLee.2.1,hLee.2.2.1⟩

private theorem facesThrough_eq (u v : V) (huv : L.graph.Adj u v) :
    LeeOrderedWeights.facesThrough L.graph.Adj (color ∘ L.colour) u v =
      (allowed L.typedHost leeModelTypes).filter (fun T => s(u,v) ∈ triEdges T) := by
  ext T
  rw [LeeOrderedWeights.facesThrough]
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hf := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      L.allowed_triple hf.1 hf.2.1 hf.2.2.1 hf.2.2.2⟩,
      mem_triEdges.mpr ⟨by simp,by simp,huv.ne⟩⟩
  · intro h
    obtain ⟨hallow,hE⟩ := mem_filter.mp h
    have hf := (mem_filter.mp hallow).2
    obtain ⟨hu,hv,_⟩ := mem_triEdges.mp hE
    have hp : ({u,v} : Finset V) ⊆ T := insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
    have hcard : (T \ {u,v}).card = 1 := by
      rw [card_sdiff_of_subset hp,hf.1,card_pair huv.ne]
    obtain ⟨z,hz⟩ := card_pos.mp (by rw [hcard]; decide : 0 < (T \ {u,v}).card)
    obtain ⟨hzT,hzUV⟩ := mem_sdiff.mp hz
    have hz1 : u ≠ z := fun he => hzUV (by simp [he])
    have hz2 : v ≠ z := fun he => hzUV (by simp [he])
    have hTe : ({u,v,z} : Finset V) = T :=
      eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hu,insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hzT⟩⟩)
        (by rw [hf.1]; simp [card_insert_of_notMem,hz1,hz2,huv.ne])
    have hAllow : IsAllowed L.typedHost leeModelTypes {u,v,z} := hTe.symm ▸ hf
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,L.allowed_triple_data hAllow⟩,hTe⟩

set_option maxHeartbeats 1600000 in
/-- The assembled triangle weights meet Paper III's physical seed condition
with a constant depending only on the number of blocks per color. -/
theorem exists_seed_constant (t : ℕ) (ht : 5 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {V : Type} [Fintype V] (L : LeeBlockLabels V t) {r : ℕ},
        L.Balanced r → 0 < r →
        ∃ φ : Finset V → ℝ, IsDiffuseSeed L.typedHost leeModelTypes C φ := by
  obtain ⟨a,ha,hw⟩ := FiveLayers.layer_weights t ht
  let C := max 1 (max (4*(t : ℝ)/3) (3/(4*(t : ℝ)*a)))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : 4*(t : ℝ)/3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 3/(4*(t : ℝ)*a) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hupper : 4*(t : ℝ) ≤ C*3 := (div_le_iff₀ (by norm_num)).mp hC₁
  have hlower : 3 ≤ C*(4*(t : ℝ)*a) := (div_le_iff₀ (by positivity)).mp hC₂
  refine ⟨C,hC,?_⟩
  intro V _ L r h hr
  obtain ⟨W,hW⟩ := L.ordered_weights_of_model h hr hw
  let φ := W.faceWeight
  have hsymm : ∀ ⦃x y⦄, L.graph.Adj x y → L.graph.Adj y x := fun {_ _} hadj => hadj.symm
  have hloop : ∀ x, ¬ L.graph.Adj x x := fun _ => L.graph.loopless.irrefl _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hb₁ : 1 / (C * Fintype.card V) ≤ (a / (r : ℝ)) / 3 := by
    rw [L.order_card h,div_div]
    push_cast
    apply (div_le_div_iff₀ (by positivity : 0 < C * (4*((t : ℝ)*r)))
      (by positivity : 0 < (r : ℝ)*3)).mpr
    calc
      1*((r : ℝ)*3) = 3*r := by ring
      _ ≤ (C*(4*(t : ℝ)*a))*r := mul_le_mul_of_nonneg_right hlower hr'.le
      _ = a*(C*(4*((t : ℝ)*r))) := by ring
  have hb₂ : (1 / (r : ℝ)) / 3 ≤ C / Fintype.card V := by
    rw [L.order_card h,div_div]
    push_cast
    apply (div_le_div_iff₀ (by positivity : 0 < (r : ℝ)*3)
      (by positivity : 0 < 4*((t : ℝ)*r))).mpr
    calc
      1*(4*((t : ℝ)*r)) = (4*(t : ℝ))*r := by ring
      _ ≤ (C*3)*r := mul_le_mul_of_nonneg_right hupper hr'.le
      _ = C*((r : ℝ)*3) := by ring
  refine ⟨φ,?_,?_⟩
  · intro T hT
    obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp hT.1
    obtain ⟨hl,hu⟩ := W.faceWeight_triple_bounds hsymm hloop (a/r) (1/r) hW
      (show LeeFace L.graph.Adj (color ∘ L.colour) x y z from L.allowed_triple_data hT)
    exact ⟨hb₁.trans hl,hu.trans hb₂⟩
  · rintro ⟨u,v⟩ huv
    rw [← L.facesThrough_eq u v huv]
    exact W.faceWeight_edge_load hsymm hloop huv

end LeeBlockLabels

#print axioms LeeBlockLabels.exists_seed_constant

end
end DLP.PaperC
