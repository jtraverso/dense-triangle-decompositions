module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset
open scoped BigOperators

namespace DLP.PaperC

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Two partitions of the same finite set into blocks of size r > 0 admit
a common transversal. Vertices with the same two labels remain distinct. -/
theorem commonTransversal (S : Finset V) (p q : V → I) {r : ℕ} (hr : 0 < r)
    (hp : ∀ i, (S.filter (fun v => p v = i)).card = r)
    (hq : ∀ i, (S.filter (fun v => q v = i)).card = r) :
    ∃ T ⊆ S, ∀ i, (T.filter (fun v => p v = i)).card = 1 ∧
      (T.filter (fun v => q v = i)).card = 1 := by
  let N (i : I) := (S.filter (fun v => p v = i)).image q
  have hsize (f : V → I) (hf : ∀ i, (S.filter (fun v => f v = i)).card = r)
      (U : Finset I) : (S.filter (fun v => f v ∈ U)).card = U.card * r := by
    rw [← sum_card_fiberwise_eq_card_filter S U f]
    simp [hf]
  have hHall (U : Finset I) : U.card ≤ (U.biUnion N).card := by
    have hsub : S.filter (fun v => p v ∈ U) ⊆
        S.filter (fun v => q v ∈ U.biUnion N) := by
      intro v hv
      obtain ⟨hvS, hpv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvS,
        mem_biUnion.mpr ⟨p v, hpv, mem_image_of_mem q (mem_filter.mpr ⟨hvS, rfl⟩)⟩⟩
    have hle := card_le_card hsub
    rw [hsize p hp, hsize q hq] at hle
    exact Nat.le_of_mul_le_mul_right hle hr
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hsurj := Finite.surjective_of_injective hfinj
  have hw (i : I) : ∃ v ∈ S, p v = i ∧ q v = f i := by
    obtain ⟨v, hv, hqv⟩ := mem_image.mp (hf i)
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2, hqv⟩
  choose w hwS hwp hwq using hw
  let T := univ.image w
  have hT : T ⊆ S := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact hwS j
  refine ⟨T, hT, fun i => ⟨?_, ?_⟩⟩
  · have heq : T.filter (fun v => p v = i) = {w i} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hvi⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp hv
        exact congrArg w ((hwp j).symm.trans hvi)
      · rintro rfl
        exact ⟨mem_image_of_mem w (mem_univ _), hwp i⟩
    rw [heq, card_singleton]
  · obtain ⟨j, hj⟩ := hsurj i
    have heq : T.filter (fun v => q v = i) = {w j} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, hvi⟩
        obtain ⟨k, _, rfl⟩ := mem_image.mp hv
        exact congrArg w (hfinj ((hwq k).symm.trans (hvi.trans hj.symm)))
      · rintro rfl
        exact ⟨mem_image_of_mem w (mem_univ _), (hwq j).trans hj⟩
    rw [heq, card_singleton]

/-- The common transversals can be chosen to partition the entire role. -/
theorem partitionIntoCommonTransversals (S : Finset V) (p q : V → I) (r : ℕ)
    (hp : ∀ i, (S.filter (fun v => p v = i)).card = r)
    (hq : ∀ i, (S.filter (fun v => q v = i)).card = r) :
    ∃ L : Fin r → Finset V,
      univ.biUnion L = S ∧
      (∀ a b, a ≠ b → Disjoint (L a) (L b)) ∧
      ∀ a i, ((L a).filter (fun v => p v = i)).card = 1 ∧
        ((L a).filter (fun v => q v = i)).card = 1 := by
  induction r generalizing S with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hpos : 0 < (S.filter (fun u => p u = p v)).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
      simp [hp] at hpos
    simp [hS]
  | succ r ih =>
    obtain ⟨T, hTS, hT⟩ := commonTransversal S p q (Nat.succ_pos r) hp hq
    have hrest (f : V → I) (hf : ∀ i, (S.filter (fun v => f v = i)).card = r + 1)
        (ht : ∀ i, (T.filter (fun v => f v = i)).card = 1) (i : I) :
        ((S \ T).filter (fun v => f v = i)).card = r := by
      have heq : (S \ T).filter (fun v => f v = i) =
          S.filter (fun v => f v = i) \ T.filter (fun v => f v = i) := by
        ext v
        simp only [mem_filter, mem_sdiff]
        tauto
      rw [heq, card_sdiff_of_subset (filter_subset_filter _ hTS), hf, ht]
      simp
    obtain ⟨L, hcover, hdisj, hL⟩ :=
      ih (S \ T) (hrest p hp (fun i => (hT i).1)) (hrest q hq (fun i => (hT i).2))
    have hsub (a : Fin r) : L a ⊆ S \ T := by
      intro v hv
      rw [← hcover]
      exact mem_biUnion.mpr ⟨a, mem_univ _, hv⟩
    have hTL (a : Fin r) : Disjoint T (L a) :=
      disjoint_left.mpr fun _ hvt hvl => (mem_sdiff.mp (hsub a hvl)).2 hvt
    refine ⟨Fin.cons T L, ?_, ?_, ?_⟩
    · ext v
      rw [mem_biUnion]
      constructor
      · rintro ⟨a, _, ha⟩
        refine Fin.cases ?_ (fun b => ?_) a ha
        · intro hv
          exact hTS (by simpa using hv)
        · intro hv
          exact (mem_sdiff.mp (hsub b (by simpa using hv))).1
      · intro hv
        by_cases hvt : v ∈ T
        · exact ⟨0, mem_univ _, by simpa using hvt⟩
        · have hvr : v ∈ univ.biUnion L := hcover ▸ mem_sdiff.mpr ⟨hv, hvt⟩
          obtain ⟨a, _, ha⟩ := mem_biUnion.mp hvr
          exact ⟨a.succ, mem_univ _, by simpa using ha⟩
    · intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · exact fun h => (h rfl).elim
      · exact fun _ => by simpa using hTL j
      · exact fun _ => by simpa using (hTL i).symm
      · exact fun h => by simpa using hdisj i j (fun hij => h (congrArg Fin.succ hij))
    · intro a i
      refine Fin.cases ?_ (fun j => ?_) a
      · simpa using hT i
      · simpa using hL j i

variable [Fintype V]

/-- Each of the original block labels restricts to a bijection on each layer. -/
theorem existsBalancedLayerLabels (p q : V → I) (r : ℕ)
    (hp : ∀ i, (univ.filter (fun v => p v = i)).card = r)
    (hq : ∀ i, (univ.filter (fun v => q v = i)).card = r) :
    ∃ layer : V → Fin r, ∀ a : Fin r,
      Function.Bijective (fun v : {v // layer v = a} => p v.1) ∧
      Function.Bijective (fun v : {v // layer v = a} => q v.1) := by
  classical
  obtain ⟨L, hcover, hdisj, hfiber⟩ := partitionIntoCommonTransversals univ p q r hp hq
  have hmem (v : V) : ∃ a, v ∈ L a := by
    have hv : v ∈ univ.biUnion L := hcover.symm ▸ mem_univ v
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hv
    exact ⟨a, ha⟩
  choose layer hlayer using hmem
  have hiff (v : V) (a : Fin r) : layer v = a ↔ v ∈ L a := by
    constructor
    · rintro rfl
      exact hlayer v
    · intro hv
      by_contra hne
      exact disjoint_left.mp (hdisj _ _ hne) (hlayer v) hv
  have hbij (f : V → I) (a : Fin r) (hc : ∀ i, ((L a).filter (fun v => f v = i)).card = 1) :
      Function.Bijective (fun v : {v // layer v = a} => f v.1) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro i
    obtain ⟨v, hv, huniq⟩ := card_eq_one_iff_existsUnique.mp (hc i)
    refine ⟨⟨v, (hiff v a).mpr (mem_filter.mp hv).1⟩, (mem_filter.mp hv).2, ?_⟩
    intro w hw
    exact Subtype.ext (huniq w.1 (mem_filter.mpr ⟨(hiff w.1 a).mp w.2, hw⟩))
  exact ⟨layer, fun a => ⟨hbij p a (fun i => (hfiber a i).1),
    hbij q a (fun i => (hfiber a i).2)⟩⟩

/-- Equal block labels give precisely the edges of a perfect matching
between two layers. -/
theorem layerMissingMatching {A B J : Type*} (p : A → J) (q : B → J)
    (hp : Function.Bijective p) (hq : Function.Bijective q) :
    ∃ e : A ≃ B, ∀ a b, p a = q b ↔ e a = b := by
  let P := Equiv.ofBijective p hp
  let Q := Equiv.ofBijective q hq
  refine ⟨P.trans Q.symm, fun a b => ?_⟩
  change P a = Q b ↔ Q.symm (P a) = b
  rw [Equiv.symm_apply_eq]

/-- Relabeling the three roles makes two missing matchings diagonal and
represents the third by a permutation of the shared index set. -/
theorem normalizeLayerMatchings {A B C J : Type*} (labelA : A ≃ J)
    (ab : A ≃ B) (ac : A ≃ C) (bc : B ≃ C) :
    ∃ (labelB : B ≃ J) (labelC : C ≃ J) (σ : Equiv.Perm J),
      (∀ a b, ab a = b ↔ labelA a = labelB b) ∧
      (∀ a c, ac a = c ↔ labelA a = labelC c) ∧
      (∀ b c, bc b = c ↔ σ (labelB b) = labelC c) := by
  let labelB := ab.symm.trans labelA
  let labelC := ac.symm.trans labelA
  let σ := (labelB.symm.trans bc).trans labelC
  refine ⟨labelB, labelC, σ, ?_, ?_, ?_⟩
  · intro a b
    change ab a = b ↔ labelA a = labelA (ab.symm b)
    rw [labelA.apply_eq_iff_eq, ab.eq_symm_apply]
  · intro a c
    change ac a = c ↔ labelA a = labelA (ac.symm c)
    rw [labelA.apply_eq_iff_eq, ac.eq_symm_apply]
  · intro b c
    simp [σ]

end DLP.PaperC

#print axioms DLP.PaperC.commonTransversal
#print axioms DLP.PaperC.partitionIntoCommonTransversals
#print axioms DLP.PaperC.existsBalancedLayerLabels
#print axioms DLP.PaperC.layerMissingMatching
#print axioms DLP.PaperC.normalizeLayerMatchings
