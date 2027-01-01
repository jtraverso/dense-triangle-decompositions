module

public import R14HardSlices

@[expose] public section

namespace DLP.Round14
open Finset

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem robust_partner_row_common (C : Complex V) (hn : 0 < C.order)
    {a b c y : V} : robustPartnerRow C a b c y ⊆ C.common a y := by
  intro z hz
  have hw := (mem_filter.mp hz).2
  have hc : 0 < (pairWitnesses C a b c y z).card := by
    have hh : 0 < C.order/10000 := by positivity
    exact_mod_cast hh.trans_le hw
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨_,_,habz,_,_,hxyz⟩ := (mem_filter.mp hx).2
  exact mem_inter.mpr ⟨C.mem_nbrs.mpr (C.tri_adj habz).2.1,
    C.mem_nbrs.mpr (C.tri_adj hxyz).2.2⟩

/-- Two robust rows of D₁ roots use the same missing-face budget on the
edge joining their anchor and their first partner vertex. -/
theorem shared_forbidden_partner_card (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 1000 ≤ C.order)
    {a b c b' c' y : V}
    (hab : C.graph.Adj a b) (hbc : C.graph.Adj b c)
    (hab' : C.graph.Adj a b') (hb'c' : C.graph.Adj b' c')
    (hy : y ∈ C.link a c) (hy' : y ∈ C.link a c')
    (hA : (((robustPartnerRow C a b c y) ∩ C.link a y).card : ℝ) ≤ C.order/200)
    (hB : (((robustPartnerRow C a b' c' y) ∩ C.link a y).card : ℝ) ≤ C.order/200) :
    (13/250 : ℝ)*C.order ≤
      ((((robustPartnerRow C a b c y \ C.link a y) ∩
          (robustPartnerRow C a b' c' y \ C.link a y))).card : ℝ) := by
  let R := robustPartnerRow C a b c y
  let S := robustPartnerRow C a b' c' y
  let X := R \ C.link a y
  let Z := S \ C.link a y
  have hn₀ : 0 < C.order := by linarith
  have hR : (1-4*d₁-3*d₂-1/100)*C.order ≤ (R.card : ℝ) :=
    host_pair_witness_slice C hd h₂ hreg hn hab hbc hy
  have hS : (1-4*d₁-3*d₂-1/100)*C.order ≤ (S.card : ℝ) :=
    host_pair_witness_slice C hd h₂ hreg hn hab' hb'c' hy'
  have hX : (1-4*d₁-3*d₂-1/100-1/200)*C.order ≤ (X.card : ℝ) := by
    have hsum : (X.card : ℝ)+(R ∩ C.link a y).card = R.card := by
      exact_mod_cast card_sdiff_add_card_inter R (C.link a y)
    change ((R ∩ C.link a y).card : ℝ) ≤ C.order/200 at hA
    linarith only [hR,hsum,hA]
  have hZ : (1-4*d₁-3*d₂-1/100-1/200)*C.order ≤ (Z.card : ℝ) := by
    have hsum : (Z.card : ℝ)+(S ∩ C.link a y).card = S.card := by
      exact_mod_cast card_sdiff_add_card_inter S (C.link a y)
    change ((S ∩ C.link a y).card : ℝ) ≤ C.order/200 at hB
    linarith only [hS,hsum,hB]
  have hm : X ∪ Z ⊆ C.missing a y := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_sdiff.mpr ⟨robust_partner_row_common C hn₀ (mem_sdiff.mp hz).1,
        (mem_sdiff.mp hz).2⟩
    · exact mem_sdiff.mpr ⟨robust_partner_row_common C hn₀ (mem_sdiff.mp hz).1,
        (mem_sdiff.mp hz).2⟩
  have hcap : ((X ∪ Z).card : ℝ) ≤ d₂*C.order :=
    (by exact_mod_cast card_le_card hm : ((X ∪ Z).card : ℝ) ≤ (C.missing a y).card).trans
      (hd.missing a y (C.tri_adj (C.mem_link.mp hy)).2.1)
  have hi : ((X ∪ Z).card : ℝ)+((X ∩ Z).card : ℝ) = X.card+Z.card := by
    exact_mod_cast card_union_add_card_inter X Z
  have hcoeff : (13/250 : ℝ) ≤ 2*(1-4*d₁-3*d₂-1/100-1/200)-d₂ := by
    linarith only [hreg,h₁]
  change (13/250 : ℝ)*C.order ≤ ((X ∩ Z).card : ℝ)
  linarith only [hX,hZ,hcap,hi,mul_le_mul_of_nonneg_right hcoeff hn₀.le]

end
end DLP.Round14

#print axioms DLP.Round14.robust_partner_row_common
#print axioms DLP.Round14.shared_forbidden_partner_card
