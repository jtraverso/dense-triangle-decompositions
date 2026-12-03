import ThreeBlockPlacementPairRecords
import ThreeBlockReserveRecordPhysical
import ThreeBlockReserveGeometry

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype J] {cell : V → C}

/-- An unordered type keeps its three cells and forgets the placement order. -/
def PlacementDemand.signature (P : PlacementDemand cell) : Multiset C :=
  {P.x,P.y,P.z}

theorem PlacementDemand.mem_signature (P : PlacementDemand cell) (a : C) :
    a ∈ P.signature ↔ P.Contains a := by
  change a ∈ P.x ::ₘ P.y ::ₘ ({P.z} : Multiset C) ↔
    P.x = a ∨ P.y = a ∨ P.z = a
  simp only [Multiset.mem_cons,Multiset.mem_singleton,eq_comm (a := a)]

private theorem PlacementDemand.signature_nodup (P : PlacementDemand cell) :
    P.signature.Nodup := by
  simp [PlacementDemand.signature, P.xy, P.xz, P.yz]

theorem PlacementDemand.signature_pair (P : PlacementDemand cell) (a b : C) :
    (∃ c, P.signature = {a,b,c}) ↔ P.Contains a ∧ P.Contains b ∧ a ≠ b := by
  constructor
  · rintro ⟨c,h⟩
    have hp := P.signature_nodup
    rw [h] at hp
    refine ⟨(P.mem_signature a).mp (by rw [h]; simp),
      (P.mem_signature b).mp (by rw [h]; simp),?_⟩
    intro he
    subst b
    simp at hp
  · rintro ⟨ha,hb,hab⟩
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((P.mem_signature a).mpr ha)
    have hb' := (P.mem_signature b).mpr hb
    rw [hs,Multiset.mem_cons] at hb'
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (hb'.resolve_left hab.symm)
    have hc : t.card = 1 := by
      have he := congrArg Multiset.card (hs.trans (congrArg (Multiset.cons a) ht))
      simp [PlacementDemand.signature] at he
      omega
    obtain ⟨c,rfl⟩ := Multiset.card_eq_one.mp hc
    exact ⟨c,hs.trans (congrArg (Multiset.cons a) ht)⟩

def placementBulkFaces (demand : J → PlacementDemand cell) (bulk : J → Prop) :
    Set (Multiset C) := {T | ∃ i, bulk i ∧ (demand i).signature = T}

private theorem placement_swap_last_signature (a b c : C) :
    ({a,b,c} : Multiset C) = {a,c,b} :=
  congrArg (Multiset.cons a) (Multiset.cons_swap b c 0)

private theorem placement_unique_signature_completion (a b : C) {c c' : C}
    (h : ({a,b,c} : Multiset C) = {a,b,c'}) : c = c' := by
  change a ::ₘ (b ::ₘ ({c} : Multiset C)) = a ::ₘ (b ::ₘ ({c'} : Multiset C)) at h
  exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right b).mp
    ((Multiset.cons_inj_right a).mp h))

theorem placement_bulk_supports_pair (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b : C) :
    SupportsPair (placementBulkFaces demand bulk) a b ↔
      a ≠ b ∧ ∃ i ∈ placementPairTypes demand a b, bulk i := by
  constructor
  · rintro ⟨c,i,hi,he⟩
    obtain ⟨ha,hb,hn⟩ := ((demand i).signature_pair a b).mp ⟨c,he⟩
    exact ⟨hn,i,(placement_mem_pair_types demand a b i).mpr ⟨ha,hb⟩,hi⟩
  · rintro ⟨hn,i,hi,hbulk⟩
    obtain ⟨ha,hb⟩ := (placement_mem_pair_types demand a b i).mp hi
    obtain ⟨c,he⟩ := ((demand i).signature_pair a b).mpr ⟨ha,hb,hn⟩
    exact ⟨c,i,hbulk,he⟩

theorem placement_bulk_pair_degree_sum (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b : C) (hne : a ≠ b) (u : ReserveFibre cell a) :
    (∑ i ∈ (placementPairTypes demand a b).filter bulk, (demand i).degree u.1) =
      ∑ i ∈ univ.filter bulk, (demand i).directedLoad u.1 b := by
  have hu : cell u.1 ≠ b := fun h => hne (u.2.symm.trans h)
  rw [placementPairTypes,filter_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : bulk i
  · by_cases ha : (demand i).Contains a <;> by_cases hb : (demand i).Contains b
    · simp [hi,ha,hb,hu,PlacementDemand.directedLoad]
    · simp [hi,hb,PlacementDemand.directedLoad]
    · have hZero := (demand i).degree_eq_zero_outside u.1 (u.2.symm ▸ ha)
      simp [hi,ha,hb,hu,hZero,PlacementDemand.directedLoad]
    · simp [hi,hb,PlacementDemand.directedLoad]
  · simp [hi]

def placementBulkQuotient (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b c : C) : ℤ :=
  ∑ i ∈ univ.filter (fun i => bulk i ∧ (demand i).signature = {a,b,c}),
    ((demand i).count : ℤ)

def placementBulkLink (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b c : C) (u : ReserveFibre cell a) : ℤ :=
  ∑ i ∈ univ.filter (fun i => bulk i ∧ (demand i).signature = {a,b,c}),
    ((demand i).degree u.1 : ℤ)

theorem placement_bulk_quotient_zero (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y z : C) (h : ({x,y,z} : Multiset C) ∉ placementBulkFaces demand bulk) :
    placementBulkQuotient demand bulk x y z = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨hb,he⟩ := (mem_filter.mp hi).2
  exact (h ⟨i,hb,he⟩).elim

theorem placement_bulk_quotient_count_le (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y z : C) (i : J) (hb : bulk i) (he : (demand i).signature = {x,y,z}) :
    ((demand i).count : ℤ) ≤ placementBulkQuotient demand bulk x y z :=
  single_le_sum (fun j _ => Int.natCast_nonneg (demand j).count)
    (mem_filter.mpr ⟨mem_univ _,hb,he⟩)

theorem placement_bulk_quotient_le_pair (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y z : C) :
    placementBulkQuotient demand bulk x y z ≤
      ∑ i ∈ (placementPairTypes demand x y).filter bulk, ((demand i).count : ℤ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hb,he⟩ := (mem_filter.mp hi).2
    obtain ⟨hx,hy,_⟩ := ((demand i).signature_pair x y).mp ⟨z,he⟩
    exact mem_filter.mpr ⟨(placement_mem_pair_types demand x y i).mpr ⟨hx,hy⟩,hb⟩
  · exact fun i _ _ => Int.natCast_nonneg (demand i).count

theorem placement_bulk_quotient_swap (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (a b c : C) :
    placementBulkQuotient demand bulk b a c = placementBulkQuotient demand bulk a b c := by
  unfold placementBulkQuotient
  have he : ({b,a,c} : Multiset C) = {a,b,c} := Multiset.cons_swap b a {c}
  rw [he]

theorem placement_bulk_quotient_swap_last (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (a b c : C) :
    placementBulkQuotient demand bulk a c b = placementBulkQuotient demand bulk a b c := by
  unfold placementBulkQuotient
  rw [placement_swap_last_signature a c b]

theorem placement_bulk_link_swap (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (a b c : C) (u : ReserveFibre cell a) :
    placementBulkLink demand bulk a c b u = placementBulkLink demand bulk a b c u := by
  unfold placementBulkLink
  rw [placement_swap_last_signature a c b]

theorem placement_bulk_link_total (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (a b c : C) :
    (∑ u : ReserveFibre cell a, placementBulkLink demand bulk a b c u) =
      placementBulkQuotient demand bulk a b c := by
  simp only [placementBulkLink,placementBulkQuotient]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he := (mem_filter.mp hi).2.2
  have ha := ((demand i).mem_signature a).mp (by rw [he]; simp)
  exact_mod_cast (demand i).sum_degree_fibre a ha

/-- The mass over all completing cells counts each compatible type once. -/
theorem placement_bulk_quotient_pair_sum [Fintype C]
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b : C) (hne : a ≠ b) :
    (∑ c, placementBulkQuotient demand bulk a b c) =
      ∑ i ∈ (placementPairTypes demand a b).filter bulk, ((demand i).count : ℤ) := by
  simp only [placementBulkQuotient,placementPairTypes,filter_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : bulk i
  · by_cases hp : (demand i).Contains a ∧ (demand i).Contains b
    · obtain ⟨c,hc⟩ := ((demand i).signature_pair a b).mpr ⟨hp.1,hp.2,hne⟩
      simp only [hi,hp,and_true,true_and,ite_true]
      rw [sum_eq_single c]
      · exact ite_eq_left hc
      · intro c' _ hn
        exact ite_eq_right (fun he =>
          hn (placement_unique_signature_completion a b (he.symm.trans hc)))
      · simp
    · have hz (c : C) : (demand i).signature ≠ {a,b,c} :=
        fun hc => hp ⟨(((demand i).signature_pair a b).mp ⟨c,hc⟩).1,
          (((demand i).signature_pair a b).mp ⟨c,hc⟩).2.1⟩
      simp only [hi,hp,true_and,and_true,ite_false,hz,sum_const_zero]
  · simp [hi]

/-- Summing over third cells yields the directed bulk degree on the pair.
The result also covers the diagonal, which has no completing type. -/
theorem placement_bulk_link_pair_sum [Fintype C]
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b : C) (u : ReserveFibre cell a) :
    (∑ c, placementBulkLink demand bulk a b c u) =
      ∑ i ∈ univ.filter bulk, ((demand i).directedLoad u.1 b : ℤ) := by
  simp only [placementBulkLink,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : bulk i
  · simp only [hi,true_and,ite_true]
    by_cases hp : (demand i).Contains a ∧ (demand i).Contains b ∧ a ≠ b
    · obtain ⟨c,hc⟩ := ((demand i).signature_pair a b).mpr hp
      rw [sum_eq_single c]
      · simp [hc,PlacementDemand.directedLoad,hp.2.1,u.2,hp.2.2]
      · intro c' _ hne
        have hn : (demand i).signature ≠ {a,b,c'} :=
          fun he => hne (placement_unique_signature_completion a b (he.symm.trans hc))
        exact ite_eq_right hn
      · simp
    · have hn (c : C) : (demand i).signature ≠ {a,b,c} :=
        fun hc => hp (((demand i).signature_pair a b).mp ⟨c,hc⟩)
      have hload : (demand i).directedLoad u.1 b = 0 := by
        by_cases hb : (demand i).Contains b ∧ cell u.1 ≠ b
        · have ha : ¬ (demand i).Contains (cell u.1) :=
            fun h => hp ⟨u.2 ▸ h,hb.1,u.2 ▸ hb.2⟩
          rw [PlacementDemand.directedLoad,ite_eq_left hb,(demand i).degree_eq_zero_outside u.1 ha]
        · simp [PlacementDemand.directedLoad,hb]
      rw [hload,Nat.cast_zero]
      exact sum_eq_zero (fun c _ => ite_eq_right (hn c))
  · simp [hi]

#print axioms placement_bulk_supports_pair
#print axioms placement_bulk_pair_degree_sum
#print axioms placement_bulk_link_total
#print axioms placement_bulk_quotient_pair_sum
#print axioms placement_bulk_link_pair_sum

end

end DLP.PaperC
