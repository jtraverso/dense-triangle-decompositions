module

public import ThreeBlockReservePhysical
public import ThreeBlockReserveGeometry

@[expose] public section

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

private theorem reserve_edge_mem {H : Host V I} {u v : V} :
    s(u,v) ∈ edges H ↔ H.G.Adj u v := by
  simp [edges]

private theorem reserve_edge_not_missing (G : Host V I) {H : Host V I} {u v : V}
    (h : H.G.Adj u v) : s(u,v) ∉ edges G \ edges H := by
  exact fun hm => (mem_sdiff.mp hm).2 (reserve_edge_mem.mpr h)

private theorem reserve_adj_of_not_missing {G H : Host V I} {u v : V}
    (hG : G.G.Adj u v) (h : s(u,v) ∉ edges G \ edges H) : H.G.Adj u v := by
  by_contra hn
  exact h (mem_sdiff.mpr ⟨reserve_edge_mem.mpr hG, fun hy => hn (reserve_edge_mem.mp hy)⟩)

private theorem reserve_clean_of_adj {G H : Host V I} {F : Set (Multiset I)}
    (hSub : H.G ≤ G.G) (hLab : G.lab = H.lab)
    {u v z : V} (huv : H.G.Adj u v) (huz : H.G.Adj u z) (hvz : H.G.Adj v z)
    (hF : ({H.lab u,H.lab v,H.lab z} : Multiset I) ∈ F) :
    ReserveClean (fun a b : V => s(a,b)) (edges G \ edges H) (IsAllowed G F) u v z :=
  ⟨reserve_labelled_triple (hSub huv) (hSub huz) (hSub hvz) (by simpa [hLab] using hF),
    reserve_edge_not_missing G huv, reserve_edge_not_missing G huz, reserve_edge_not_missing G hvz⟩

/-- Positive clone supply builds all seven faces of the octahedral replacement.
Only the three original root pairs may be missing. -/
theorem reserve_octahedralClones_of_supply {G H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} (hSub : H.G ≤ G.G) (hLab : G.lab = H.lab)
    (h : ReserveCloneSupply H F m) (hm : 0 < m) :
    ReserveOctahedralClones (fun a b : V => s(a,b)) (edges G \ edges H) (IsAllowed G F) := by
  intro u v z hT
  obtain ⟨huv,huz,hvz,ht⟩ := reserve_allowed_data hT
  have ht' : ({H.lab u,H.lab v,H.lab z} : Multiset I) ∈ F := by simpa [hLab] using ht
  obtain ⟨pUV,pUZ,pVZ⟩ := SupportsPair.of_triple ht'
  obtain ⟨x,hx,hxa,_⟩ := reserve_exists_clone h hm (H.lab u) {v,z} {u,v,z}
    (card_le_two.trans (by decide)) (card_le_three.trans (by decide)) (by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact pUV
      · exact pUZ)
  obtain ⟨y,hy,hya,_⟩ := reserve_exists_clone h hm (H.lab v) {u,z,x} {u,v,z,x}
    (card_le_three.trans (by decide)) (card_le_four.trans (by decide)) (by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact pUV.symm
      · exact pVZ
      · rw [hx]
        exact pUV.symm)
  obtain ⟨w,hw,hwa,_⟩ := reserve_exists_clone h hm (H.lab z) {u,v,x,y} {u,v,z,x,y}
    card_le_four card_le_five (by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact pUZ.symm
      · exact pVZ.symm
      · rw [hx]
        exact pUZ.symm
      · rw [hy]
        exact pVZ.symm)
  have hxv := hxa v (by simp)
  have hxz := hxa z (by simp)
  have huy := (hya u (by simp)).symm
  have hyz := hya z (by simp)
  have hxy := (hya x (by simp)).symm
  have huw := (hwa u (by simp)).symm
  have hvw := (hwa v (by simp)).symm
  have hxw := (hwa x (by simp)).symm
  have hyw := (hwa y (by simp)).symm
  refine ⟨x,y,w,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨reserve_labelled_triple huv (hSub huw) (hSub hvw) (by simpa only [hLab,hw] using ht'),
      Or.inl ⟨reserve_edge_not_missing G huw,reserve_edge_not_missing G hvw⟩⟩
  · exact ⟨reserve_labelled_triple (hSub huy) huz (hSub hyz) (by simpa only [hLab,hy] using ht'),
      Or.inr (Or.inl ⟨reserve_edge_not_missing G huy,reserve_edge_not_missing G hyz⟩)⟩
  · exact ⟨reserve_labelled_triple (hSub hxv) (hSub hxz) hvz (by simpa only [hLab,hx] using ht'),
      Or.inr (Or.inr ⟨reserve_edge_not_missing G hxv,reserve_edge_not_missing G hxz⟩)⟩
  · exact reserve_clean_of_adj hSub hLab hxy hxw hyw (by simpa only [hx,hy,hw] using ht')
  · exact reserve_clean_of_adj hSub hLab huy huw hyw (by simpa only [hy,hw] using ht')
  · exact reserve_clean_of_adj hSub hLab hxv hxw hvw (by simpa only [hx,hw] using ht')
  · exact reserve_clean_of_adj hSub hLab hxy hxz hyz (by simpa only [hx,hy] using ht')

/-- A candidate canonical third vertex, independent of the orientation of
the unordered missing edge. -/
def reserveCanonicalCandidate (H : Host V I) (F : Set (Multiset I))
    (e : Sym2 V) (c : V) : Prop :=
  ∃ u v : V, s(u,v) = e ∧ H.G.Adj u c ∧ H.G.Adj v c ∧
    ({H.lab u,H.lab v,H.lab c} : Multiset I) ∈ F

def reserveCanonicalColumn (H : Host V I) (F : Set (Multiset I))
    (e : Sym2 V) : Sym2 V → ℤ :=
  if h : ∃ c, reserveCanonicalCandidate H F e c then
    ind (triEdges (insert (Classical.choose h) e.toFinset))
  else 0

omit [Fintype V] in
private theorem reserve_candidate_data {H : Host V I} {F : Set (Multiset I)}
    {u v c : V} (h : reserveCanonicalCandidate H F s(u,v) c) :
    H.G.Adj u c ∧ H.G.Adj v c ∧ ({H.lab u,H.lab v,H.lab c} : Multiset I) ∈ F := by
  obtain ⟨a,b,he,hac,hbc,ht⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hac,hbc,ht⟩
  · exact ⟨hbc,hac,by simpa [Multiset.cons_swap] using ht⟩

/-- Positive clone supply constructs all six surviving faces for a change
of canonical completion. -/
theorem reserve_canonicalClones_of_supply {G H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} (hSub : H.G ≤ G.G) (hLab : G.lab = H.lab)
    (h : ReserveCloneSupply H F m) (hm : 0 < m) :
    ReserveCanonicalClones (fun a b : V => s(a,b)) (edges G \ edges H)
      (IsAllowed G F) (reserveCanonicalColumn H F) := by
  intro u v z hT _ huz hvz
  obtain ⟨guv,guz,gvz,ht⟩ := reserve_allowed_data hT
  have huzH := reserve_adj_of_not_missing guz huz
  have hvzH := reserve_adj_of_not_missing gvz hvz
  have ht' : ({H.lab u,H.lab v,H.lab z} : Multiset I) ∈ F := by simpa [hLab] using ht
  have hex : ∃ c, reserveCanonicalCandidate H F s(u,v) c :=
    ⟨z,u,v,rfl,huzH,hvzH,ht'⟩
  let c := Classical.choose hex
  obtain ⟨huc,hvc,htc⟩ := reserve_candidate_data (Classical.choose_spec hex)
  change H.G.Adj u c at huc
  change H.G.Adj v c at hvc
  change ({H.lab u,H.lab v,H.lab c} : Multiset I) ∈ F at htc
  obtain ⟨pUV,pUZ,pVZ⟩ := SupportsPair.of_triple ht'
  obtain ⟨_,pUC,pVC⟩ := SupportsPair.of_triple htc
  obtain ⟨x,hx,hxa,_⟩ := reserve_exists_clone h hm (H.lab u) {v,z,c} {u,v,z,c}
    (card_le_three.trans (by decide)) (card_le_four.trans (by decide)) (by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact pUV
      · exact pUZ
      · exact pUC)
  obtain ⟨y,hy,hya,_⟩ := reserve_exists_clone h hm (H.lab v) {u,z,c,x} {u,v,z,c,x}
    card_le_four card_le_five (by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact pUV.symm
      · exact pVZ
      · exact pVC
      · rw [hx]
        exact pUV.symm)
  have hxv := hxa v (by simp)
  have hxz := hxa z (by simp)
  have hxc := hxa c (by simp)
  have huy := (hya u (by simp)).symm
  have hyz := hya z (by simp)
  have hyc := hya c (by simp)
  have hxy := (hya x (by simp)).symm
  refine ⟨c,x,y,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [reserveCanonicalColumn, dite_eq_left hex, Sym2.toFinset_mk_eq,
      reserveTriangleColumn_eq_ind guv.ne huc.ne hvc.ne]
    have hset : (insert c ({u,v} : Finset V)) = {u,v,c} := by
      ext s
      simp only [mem_insert,mem_singleton]
      tauto
    rw [← hset]
  · exact reserve_clean_of_adj hSub hLab huy huzH hyz (by simpa only [hy] using ht')
  · exact reserve_clean_of_adj hSub hLab hxv hxz hvzH (by simpa only [hx] using ht')
  · exact reserve_clean_of_adj hSub hLab hxy hxc hyc (by simpa only [hx,hy] using htc)
  · exact reserve_clean_of_adj hSub hLab huy huc hyc (by simpa only [hy] using htc)
  · exact reserve_clean_of_adj hSub hLab hxv hxc hvc (by simpa only [hx] using htc)
  · exact reserve_clean_of_adj hSub hLab hxy hxz hyz (by simpa only [hx,hy] using ht')

/-- The integer reserve-lattice transfer, with the local replacements
constructed from positive clone supply. -/
theorem reserve_isPhysical_of_clone_supply {G H : Host V I} {F : Set (Multiset I)}
    {J : Finset (Sym2 V)} {m : ℕ} (hSub : H.G ≤ G.G) (hLab : G.lab = H.lab)
    (h : ReserveCloneSupply H F m) (hm : 0 < m)
    (hFull : IsPhysical G F J) (hSupport : J ⊆ edges H) : IsPhysical H F J := by
  refine reserve_isPhysical_of_local_clones F (edges G \ edges H) (reserveCanonicalColumn H F)
    ?_ (reserve_canonicalClones_of_supply hSub hLab h hm)
    (reserve_octahedralClones_of_supply hSub hLab h hm) hFull ?_
  · intro u v z hc
    obtain ⟨huv,huz,hvz,ht⟩ := reserve_allowed_data hc.1
    exact reserve_labelled_triple (reserve_adj_of_not_missing huv hc.2.1)
      (reserve_adj_of_not_missing huz hc.2.2.1) (reserve_adj_of_not_missing hvz hc.2.2.2)
      (by simpa [hLab] using ht)
  · exact disjoint_of_subset_right hSupport sdiff_disjoint

#print axioms reserve_octahedralClones_of_supply
#print axioms reserve_canonicalClones_of_supply
#print axioms reserve_isPhysical_of_clone_supply

end

end DLP.PaperC
