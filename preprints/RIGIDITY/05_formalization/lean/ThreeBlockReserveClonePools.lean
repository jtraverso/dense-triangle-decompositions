module

public import ThreeBlockReserveCanonicalPool

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- Three successive choices from the octahedral pools produce the
four clean faces and the retained sides of the three wedges. -/
theorem reserve_octahedral_clone_pools {H : Host V I} {F : Set (Multiset I)} {m : ℕ}
    (hSupply : ReserveCloneSupply H F m) {u v z : V}
    (hz : ({H.lab u,H.lab v,H.lab z} : Multiset I) ∈ F) :
    ∃ (X : Finset V) (Y : V → Finset V) (Z : V → V → Finset V),
      m ≤ X.card ∧
      (∀ x ∈ X, m ≤ (Y x).card) ∧
      (∀ x ∈ X, ∀ y ∈ Y x, m ≤ (Z x y).card) ∧
      ∀ x ∈ X, ∀ y ∈ Y x, ∀ w ∈ Z x y,
        H.lab x = H.lab u ∧ H.lab y = H.lab v ∧ H.lab w = H.lab z ∧
        H.G.Adj u w ∧ H.G.Adj v w ∧ H.G.Adj u y ∧ H.G.Adj z y ∧
        H.G.Adj v x ∧ H.G.Adj z x ∧
        IsAllowed H F {x,y,w} ∧ IsAllowed H F {u,y,w} ∧
        IsAllowed H F {x,v,w} ∧ IsAllowed H F {x,y,z} := by
  obtain ⟨pUV,pUZ,pVZ⟩ := SupportsPair.of_triple hz
  let X := reserveClonePool H (H.lab u) {v,z} {u,v,z}
  let Y (x : V) := reserveClonePool H (H.lab v) {u,z,x} {u,v,z,x}
  let Z (x y : V) := reserveClonePool H (H.lab z) {u,v,x,y} {u,v,z,x,y}
  have hx_data (x : V) (hx : x ∈ X) :
      H.lab x = H.lab u ∧ ∀ a ∈ ({v,z} : Finset V), H.G.Adj x a :=
    ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  have hy_data (x y : V) (hy : y ∈ Y x) :
      H.lab y = H.lab v ∧ ∀ a ∈ ({u,z,x} : Finset V), H.G.Adj y a :=
    ⟨(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2.1⟩
  refine ⟨X,Y,Z,?_,?_,?_,?_⟩
  · apply hSupply _ _ _ (card_le_two.trans (by decide)) (card_le_three.trans (by decide))
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact pUV
    · exact pUZ
  · intro x hx
    have hxl := (hx_data x hx).1
    apply hSupply _ _ _ (card_le_three.trans (by decide)) (card_le_four.trans (by decide))
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact pUV.symm
    · exact pVZ
    · rw [hxl]
      exact pUV.symm
  · intro x hx y hy
    have hxl := (hx_data x hx).1
    have hyl := (hy_data x y hy).1
    apply hSupply _ _ _ card_le_four card_le_five
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact pUZ.symm
    · exact pVZ.symm
    · rw [hxl]
      exact pUZ.symm
    · rw [hyl]
      exact pVZ.symm
  · intro x hx y hy w hw
    obtain ⟨hxl,hxa⟩ := hx_data x hx
    obtain ⟨hyl,hya⟩ := hy_data x y hy
    have hwl : H.lab w = H.lab z := (mem_filter.mp hw).2.1
    have hwa : ∀ a ∈ ({u,v,x,y} : Finset V), H.G.Adj w a := (mem_filter.mp hw).2.2.1
    have hxv := hxa v (by simp)
    have hxz := hxa z (by simp)
    have huy := (hya u (by simp)).symm
    have hyz := hya z (by simp)
    have hxy := (hya x (by simp)).symm
    have huw := (hwa u (by simp)).symm
    have hvw := (hwa v (by simp)).symm
    have hxw := (hwa x (by simp)).symm
    have hyw := (hwa y (by simp)).symm
    exact ⟨hxl,hyl,hwl,huw,hvw,huy,hyz.symm,hxv.symm,hxz.symm,
      reserve_labelled_triple hxy hxw hyw (by simpa only [hxl,hyl,hwl] using hz),
      reserve_labelled_triple huy huw hyw (by simpa only [hyl,hwl] using hz),
      reserve_labelled_triple hxv hxw hvw (by simpa only [hxl,hwl] using hz),
      reserve_labelled_triple hxy hxz hyz (by simpa only [hxl,hyl] using hz)⟩

/-- The two repair choices are full candidate pools. Every pair of
successive choices gives all six surviving faces for the selected
canonical completion. -/
theorem reserve_canonical_repair_pools {H : Host V I} {F : Set (Multiset I)} {m : ℕ}
    (hSupply : ReserveCloneSupply H F m) {u v z c : V}
    (huz : H.G.Adj u z) (hvz : H.G.Adj v z)
    (hz : ({H.lab u,H.lab v,H.lab z} : Multiset I) ∈ F)
    (hc : reserveCanonicalCandidate H F s(u,v) c) :
    ∃ (X : Finset V) (Y : V → Finset V), m ≤ X.card ∧
      (∀ x ∈ X, m ≤ (Y x).card) ∧
      ∀ x ∈ X, ∀ y ∈ Y x,
        IsAllowed H F {u,y,z} ∧ IsAllowed H F {x,v,z} ∧ IsAllowed H F {x,y,c} ∧
        IsAllowed H F {u,y,c} ∧ IsAllowed H F {x,v,c} ∧ IsAllowed H F {x,y,z} := by
  have hdata : H.G.Adj u c ∧ H.G.Adj v c ∧ ({H.lab u,H.lab v,H.lab c} : Multiset I) ∈ F := by
    obtain ⟨a,b,he,hac,hbc,ht⟩ := hc
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hac,hbc,ht⟩
    · exact ⟨hbc,hac,by simpa [Multiset.cons_swap] using ht⟩
  obtain ⟨huc,hvc,htc⟩ := hdata
  obtain ⟨pUV,pUZ,pVZ⟩ := SupportsPair.of_triple hz
  obtain ⟨_,pUC,pVC⟩ := SupportsPair.of_triple htc
  let X := reserveClonePool H (H.lab u) {v,z,c} {u,v,z,c}
  let Y (x : V) := reserveClonePool H (H.lab v) {u,z,c,x} {u,v,z,c,x}
  have hx_data (x : V) (hx : x ∈ X) :
      H.lab x = H.lab u ∧ ∀ a ∈ ({v,z,c} : Finset V), H.G.Adj x a := by
    exact ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  refine ⟨X,Y,?_,?_,?_⟩
  · apply hSupply _ _ _ (card_le_three.trans (by decide)) (card_le_four.trans (by decide))
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact pUV
    · exact pUZ
    · exact pUC
  · intro x hx
    have hxl := (hx_data x hx).1
    apply hSupply _ _ _ card_le_four card_le_five
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact pUV.symm
    · exact pVZ
    · exact pVC
    · rw [hxl]
      exact pUV.symm
  · intro x hx y hy
    obtain ⟨hxl,hxa⟩ := hx_data x hx
    have hyl : H.lab y = H.lab v := (mem_filter.mp hy).2.1
    have hya : ∀ a ∈ ({u,z,c,x} : Finset V), H.G.Adj y a := (mem_filter.mp hy).2.2.1
    have hxv := hxa v (by simp)
    have hxz := hxa z (by simp)
    have hxc := hxa c (by simp)
    have huy := (hya u (by simp)).symm
    have hyz := hya z (by simp)
    have hyc := hya c (by simp)
    have hxy := (hya x (by simp)).symm
    exact ⟨reserve_labelled_triple huy huz hyz (by simpa only [hyl] using hz),
      reserve_labelled_triple hxv hxz hvz (by simpa only [hxl] using hz),
      reserve_labelled_triple hxy hxc hyc (by simpa only [hxl,hyl] using htc),
      reserve_labelled_triple huy huc hyc (by simpa only [hyl] using htc),
      reserve_labelled_triple hxv hxc hvc (by simpa only [hxl] using htc),
      reserve_labelled_triple hxy hxz hyz (by simpa only [hxl,hyl] using hz)⟩

#print axioms reserve_octahedral_clone_pools
#print axioms reserve_canonical_repair_pools

end

end DLP.PaperC
