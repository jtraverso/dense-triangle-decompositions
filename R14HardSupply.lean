module

public import R14Layers
public import R14CubicSupply
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import RequestProject.TypedTriangle.Basic

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def hardLayer (C : Complex V) (j : ℕ) : Finset (Finset V) :=
  C.graph.cliqueFinset 3 \ absorbableLayer C j

omit [DecidableEq V] in
private theorem hard_row_nonempty (C : Complex V) (hn : 0 < C.order)
    (R : Finset V) (hR : (3/25 : ℝ)*C.order ≤ R.card) : R.Nonempty := by
  apply card_pos.mp
  have h : (0 : ℝ) < R.card := (by positivity : 0 < (3/25 : ℝ)*C.order).trans_le hR
  exact_mod_cast h

private theorem anchored_hard_supply (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (j : ℕ) {a b c : V}
    (hT : ({a,b,c} : Finset V) ∈ hardLayer C (j+1)) :
    (81/2500 : ℝ)*C.order^2 ≤
      (((hardLayer C j).filter (fun T => a ∈ T)).card : ℝ) := by
  have hc := mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1
  obtain ⟨Y,hY,hsize,hrows⟩ :=
    hard_layer_partner_supply C hd h₂ hreg hn j hc (mem_sdiff.mp hT).2
  let R (y : V) := (robustPartnerRow C a b c y).filter
    (fun z => ({a,y,z} : Finset V) ∉ absorbableLayer C j)
  let U := (hardLayer C j).filter (fun T => a ∈ T)
  have hcount : (∑ y ∈ Y, (R y).card) ≤ 2*U.card := by
    apply ordered_partner_count a Y R U
    · intro y hy he
      exact (mem_sdiff.mp (hY hy)).2 (by simp [he])
    · intro y hy z hz
      obtain ⟨hr,hnmem⟩ := mem_filter.mp hz
      have hf := (mem_sdiff.mp (mem_filter.mp hr).1).2
      have hp := robust_partner_row_mem C (by linarith : 0 < C.order)
        hc (mem_sdiff.mp (hY hy)).2 hr
      refine ⟨fun h => hf (by simp [h]),fun h => hf (by simp [h]),?_⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hnmem⟩,by simp⟩
  have hsum : (∑ y ∈ Y, ((R y).card : ℝ)) ≤ 2*(U.card : ℝ) := by exact_mod_cast hcount
  have hycount : (Y.card : ℝ)*((3/25 : ℝ)*C.order) ≤ ∑ y ∈ Y, ((R y).card : ℝ) := calc
    _ = ∑ _ ∈ Y, (3/25 : ℝ)*C.order := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun y hy => (hrows y hy).2)
  have hprod := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ (3/25 : ℝ)*C.order)
  linarith only [hprod,hycount,hsum]

/-- R14 Lemma 14.5, with the actual D₂ and D₄ layers of the host. -/
theorem hard_layer_two_cubic_supply (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (hD : (hardLayer C 4).Nonempty) :
    C.order^3/200 ≤ ((hardLayer C 2).card : ℝ) := by
  obtain ⟨T,hT⟩ := hD
  have hc := mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hc.card_eq
  obtain ⟨Y,hY,hsize,hrows⟩ :=
    hard_layer_partner_supply C hd h₂ hreg hn 3 hc (mem_sdiff.mp hT).2
  let D := hardLayer C 2
  have hanchors (y : V) (hy : y ∈ Y) :
      (81/2500 : ℝ)*C.order^2 ≤ ((D.filter (fun T => y ∈ T)).card : ℝ) := by
    obtain ⟨z,hz⟩ := hard_row_nonempty C (by linarith : 0 < C.order) _ (hrows y hy).2
    obtain ⟨hzRob,hzHard⟩ := mem_filter.mp hz
    have hQD : ({a,y,z} : Finset V) ∈ hardLayer C 3 := by
      have hp := robust_partner_row_mem C (by linarith : 0 < C.order) hc
        (mem_sdiff.mp (hY hy)).2 hzRob
      exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hzHard⟩
    have hr : ({y,a,z} : Finset V) = {a,y,z} := insert_comm y a {z}
    exact anchored_hard_supply C hd h₂ hreg hn 2 (hr.symm ▸ hQD)
  have hsum : (∑ v : V, ((D.filter fun T => v ∈ T).card : ℝ)) = 3*D.card := by
    exact_mod_cast sum_triangle_anchor_counts D (fun _ h => (mem_cliqueFinset_iff.mp
      (mem_sdiff.mp h).1).card_eq)
  have hprod : (Y.card : ℝ)*((81/2500 : ℝ)*C.order^2) ≤ 3*D.card := calc
    _ = ∑ _ ∈ Y, (81/2500 : ℝ)*C.order^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ Y, ((D.filter fun T => v ∈ T).card : ℝ) := sum_le_sum hanchors
    _ ≤ ∑ v : V, ((D.filter fun T => v ∈ T).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := hsum
  have hmul := mul_le_mul_of_nonneg_right hsize
    (by positivity : 0 ≤ (81/2500 : ℝ)*C.order^2)
  have hn3 : 0 ≤ C.order^3 := pow_nonneg C.order_nonneg 3
  change C.order^3/200 ≤ (D.card : ℝ)
  linarith only [hprod,hmul,hn3]

/-- Select a D₂ triangle with all its vertices and all its edges
outside the respective protected sets. -/
theorem fresh_hard_layer_two (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (hD : (hardLayer C 4).Nonempty)
    (S : Finset V) (D : SimpleGraph V) [DecidableRel D.Adj] {d : ℕ}
    (hdeg : ∀ u, (D.neighborFinset u).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9) :
    ∃ T ∈ hardLayer C 2, Disjoint T S ∧ Disjoint (TypedTriangle.triEdges T) D.edgeFinset := by
  let A := (S ×ˢ (univ : Finset V) ×ˢ (univ : Finset V)).image
    (fun p => ({p.1,p.2.1,p.2.2} : Finset V))
  let B := (D.edgeFinset ×ˢ (univ : Finset V)).image (fun p => insert p.2 p.1.toFinset)
  have hAc : (A.card : ℝ) ≤ S.card*C.order^2 := by
    have h := card_image_le (s := S ×ˢ (univ : Finset V) ×ˢ (univ : Finset V))
      (f := fun p => ({p.1,p.2.1,p.2.2} : Finset V))
    have h' : A.card ≤ S.card*(Fintype.card V)^2 := by simpa [A,card_product,pow_two] using h
    unfold Complex.order
    exact_mod_cast h'
  have hBc : (B.card : ℝ) ≤ D.edgeFinset.card*C.order := by
    have h := card_image_le (s := D.edgeFinset ×ˢ (univ : Finset V))
      (f := fun p => insert p.2 p.1.toFinset)
    have h' : B.card ≤ D.edgeFinset.card*Fintype.card V := by simpa [B,card_product] using h
    unfold Complex.order
    exact_mod_cast h'
  have hE : 2*(D.edgeFinset.card : ℝ) ≤ C.order*d := by
    have h : 2*D.edgeFinset.card ≤ Fintype.card V*d := calc
      _ = ∑ v, D.degree v := D.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : V, d := sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
    unfold Complex.order
    exact_mod_cast h
  have hAB : ((A ∪ B).card : ℝ) ≤ A.card+B.card := by exact_mod_cast card_union_le A B
  have hn₀ : 0 < C.order := by linarith
  have hn₃ : 0 < C.order^3 := by positivity
  have hE' := mul_le_mul_of_nonneg_right hE hn₀.le
  have hd' : 0 ≤ (d : ℝ)*C.order^2 := by positivity
  have hS' : ((S.card : ℝ)+d)*C.order^2 ≤ (C.order/10^9)*C.order^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (sq_nonneg _)
  have hbad : ((A ∪ B).card : ℝ) < C.order^3/200 := by
    nlinarith only [hAc,hBc,hAB,hE',hd',hS',hn₃]
  obtain ⟨T,hT,havoid⟩ := exists_mem_notMem_of_card_lt_card
    (by exact_mod_cast hbad.trans_le (hard_layer_two_cubic_supply C hd h₂ hreg hn hD) :
      (A ∪ B).card < (hardLayer C 2).card)
  have hc := (mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1).card_eq
  refine ⟨T,hT,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · intro v hv hvS
    have hcard : (T.erase v).card = 2 := by rw [card_erase_of_mem hv,hc]
    obtain ⟨y,z,_,h⟩ := card_eq_two.mp hcard
    have ht : ({v,y,z} : Finset V) = T := by rw [← h,insert_erase hv]
    apply havoid
    exact mem_union_left _ (mem_image.mpr ⟨(v,y,z),
      mem_product.mpr ⟨hvS,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,ht⟩)
  · intro e heT heD
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,huv⟩ := TypedTriangle.mem_triEdges.mp heT
      have hsub : ({u,v} : Finset V) ⊆ T := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hu
        · exact (mem_singleton.mp ha).symm ▸ hv
      have hcard : (T \ {u,v}).card = 1 := by
        have h := card_sdiff_add_card_eq_card hsub
        rw [hc,card_pair huv] at h
        omega
      obtain ⟨z,hz⟩ := card_eq_one.mp hcard
      have ht : insert z s(u,v).toFinset = T := by
        rw [Sym2.toFinset_mk_eq,← singleton_union,← hz,sdiff_union_of_subset hsub]
      apply havoid
      exact mem_union_right _ (mem_image.mpr
        ⟨(s(u,v),z),mem_product.mpr ⟨heD,mem_univ _⟩,ht⟩)

end
end DLP.Round14

#print axioms DLP.Round14.hard_layer_two_cubic_supply
#print axioms DLP.Round14.fresh_hard_layer_two
