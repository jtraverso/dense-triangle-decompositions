module

public import DLP.IntegralAudit.CoverBudget
public import R11CoverConflictBudget
public import R11AbsorberDegreeLedger

@[expose] public section

namespace DLP.Round16
open Finset Round11

noncomputable section
open Classical

set_option maxHeartbeats 2500000 in
/-- Deterministically choose reserve apices at fixed tolerance. The
forbidden vertices are those at the usage cap, earlier apices on
incident roots, and endpoints of roots using a current endpoint as
apex. Their sizes give the R16 exclusion budget. -/
theorem deterministic_reserve_cover {V : Type*} [Fintype V] [Nonempty V]
    (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e) (hne : ∀ e ∈ L, u e ≠ v e)
    (candidate : Sym2 V → Finset V) (D K : ℕ) (hK : 16 ≤ K) (hKn : K ≤ Fintype.card V)
    (hKD : 64 * Fintype.card V * D ≤ K^2)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ f ∈ L, K ≤ (candidate f).card)
    (hside : ∀ f ∈ L, ∀ z ∈ candidate f, z ≠ u f ∧ z ≠ v f ∧ reserveSides (u f) (v f) z ⊆ X) :
    ∃ z : (↥L) → V, (∀ f, z f ∈ candidate f.val) ∧
      ∀ f g, f ≠ g → Disjoint (reserveSides (u f.val) (v f.val) (z f))
        (reserveSides (u g.val) (v g.val) (z g)) := by
  let n := Fintype.card V
  let T := K/8
  have hcount : 2 * L.card ≤ n * D := by
    have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset V)) (t := L) (r := fun w e => w ∈ e)
    simp only [bipartiteAbove, bipartiteBelow] at hsum
    have hcol (e : Sym2 V) (he : e ∈ L) : ((univ : Finset V).filter (fun w => w ∈ e)).card = 2 := by
      rw [← hlabel e he]
      have heq : (univ : Finset V).filter (fun w => w ∈ s(u e,v e)) = {u e,v e} := by
        ext w
        simp [Sym2.mem_iff]
      rw [heq,card_pair (hne e he)]
    calc
      _ = ∑ e ∈ L, ((univ : Finset V).filter (fun w => w ∈ e)).card := by
        rw [sum_congr rfl hcol]; simp [mul_comm]
      _ = ∑ w : V, (L.filter (fun e => w ∈ e)).card := hsum.symm
      _ ≤ ∑ _w : V, D := sum_le_sum (fun w _ => hdeg w)
      _ = _ := by simp [n]
  have hpartial (S : Finset (Sym2 V)) (hSL : S ⊆ L) :
      ∃ z : Sym2 V → V, (∀ f ∈ S, z f ∈ candidate f) ∧
        (S : Set (Sym2 V)).PairwiseDisjoint (fun f => reserveSides (u f) (v f) (z f)) ∧
        ∀ w, (S.filter (fun f => z f = w)).card ≤ T := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice ‹Nonempty V›,by simp,by simp,by simp⟩
    | @insert f S hf ih =>
      have hfL := hSL (mem_insert_self _ _)
      have hSL' : S ⊆ L := (subset_insert _ _).trans hSL
      obtain ⟨z,hz,hpair,hcap⟩ := ih hSL'
      let capped := (univ : Finset V).filter (fun w => T ≤ (S.filter (fun e => z e = w)).card)
      let near := (S.filter (fun e => u f ∈ e ∨ v f ∈ e)).image z
      let cross := (S.filter (fun e => z e = u f ∨ z e = v f)).biUnion Sym2.toFinset
      have hcapped : capped.card * T ≤ S.card := by
        have hc := absorber_auxiliary_cap S (fun e => ({z e} : Finset V)) T 1 (by simp)
        simpa [capped, eq_comm, mul_comm T] using hc
      have hnear : near.card ≤ 2*D := by
        have hsub : S.filter (fun e => u f ∈ e ∨ v f ∈ e) ⊆
            L.filter (fun e => u f ∈ e) ∪ L.filter (fun e => v f ∈ e) := by
          intro e he
          obtain ⟨he,h⟩ := mem_filter.mp he
          exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hSL' he,h⟩)
            (fun h => mem_filter.mpr ⟨hSL' he,h⟩))
        exact card_image_le.trans ((card_le_card hsub).trans ((card_union_le _ _).trans
          (by have ha := hdeg (u f); have hb := hdeg (v f); omega)))
      have hcross : cross.card ≤ 4*T := by
        have hsub : S.filter (fun e => z e = u f ∨ z e = v f) ⊆
            S.filter (fun e => z e = u f) ∪ S.filter (fun e => z e = v f) := by
          intro e he
          obtain ⟨he,h⟩ := mem_filter.mp he
          exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨he,h⟩) (fun h => mem_filter.mpr ⟨he,h⟩))
        have hc := card_biUnion_le_card_mul (S.filter (fun e => z e = u f ∨ z e = v f)) Sym2.toFinset 2
          (fun e _ => by induction e using Sym2.ind; rw [Sym2.toFinset_mk_eq]; exact (card_insert_le _ _).trans (by simp))
        have ha := hcap (u f)
        have hb := hcap (v f)
        have hu := card_union_le (S.filter (fun e => z e = u f)) (S.filter (fun e => z e = v f))
        have hf := card_le_card hsub
        dsimp only [cross]
        omega
      have hbudget : capped.card + 2*D + 4*T < K := by
        obtain ⟨hlo,hhi⟩ := IntegralAudit.cover_cap K hK
        have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (by omega : 0 < Fintype.card V))
        have hcap' : 2 * (capped.card * T) ≤ n * D :=
          (Nat.mul_le_mul_left 2 (hcapped.trans (card_le_card hSL'))).trans hcount
        have hlo' : (K : ℝ) ≤ 16*(T : ℝ) := by exact_mod_cast hlo
        have hhi' : 8*(T : ℝ) ≤ (K : ℝ) := by exact_mod_cast hhi
        have hcap'' : 2*((capped.card : ℝ)*(T : ℝ)) ≤ (n : ℝ)*(D : ℝ) := by exact_mod_cast hcap'
        have hb := IntegralAudit.cover_exclusions n K D T capped.card hn (by exact_mod_cast (by omega : 0 < K))
          (by exact_mod_cast hKn) (by positivity)
          (by linarith) (by linarith) (by exact_mod_cast hKD) (by positivity) (by linarith)
        exact_mod_cast hb
      let bad := capped ∪ near ∪ cross
      have hbad : bad.card < K := by
        have ha := card_union_le capped near
        have hb := card_union_le (capped ∪ near) cross
        dsimp only [bad]
        omega
      have hgood : ((candidate f) \ bad).Nonempty := by
        by_contra h
        have hs := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
        exact (not_lt_of_ge ((hcand f hfL).trans (card_le_card hs))) hbad
      obtain ⟨w,hw⟩ := hgood
      obtain ⟨hw,hwb⟩ := mem_sdiff.mp hw
      have hwcap : w ∉ capped := fun h => hwb (mem_union_left _ (mem_union_left _ h))
      have hnew (e : Sym2 V) (he : e ∈ S) : Disjoint (reserveSides (u f) (v f) w) (reserveSides (u e) (v e) (z e)) := by
        by_contra h
        obtain ⟨hwu,hwv,hX⟩ := hside f hfL w hw
        have heL : s(u e,v e) ∈ L := by rw [hlabel e (hSL' he)]; exact hSL' he
        rcases reserve_conflict_cases X L hXL hX hwu hwv heL h with h | h
        · rw [hlabel e (hSL' he)] at h
          exact hwb (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,h.1⟩,h.2⟩)))
        · rw [hlabel e (hSL' he)] at h
          exact hwb (mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,h.2.2⟩,by simpa using h.2.1⟩))
      let z' := Function.update z f w
      have hold e (he : e ∈ S) : z' e = z e := Function.update_of_ne (ne_of_mem_of_not_mem he hf) _ _
      have hf' : z' f = w := Function.update_self _ _ _
      refine ⟨z',?_,?_,?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | heS
        · rwa [hf']
        · rw [hold e heS]; exact hz e heS
      · intro e he g hg heg
        change Disjoint (reserveSides (u e) (v e) (z' e)) (reserveSides (u g) (v g) (z' g))
        rcases mem_insert.mp he with rfl | heS
        · have hg := (mem_insert.mp hg).resolve_left heg.symm
          rw [hf',hold _ hg]; exact hnew g hg
        · rcases mem_insert.mp hg with rfl | hgS
          · rw [hold _ heS,hf']; exact (hnew e heS).symm
          · rw [hold _ heS,hold _ hgS]; exact hpair heS hgS heg
      · intro a
        have hs : S.filter (fun e => z' e = a) = S.filter (fun e => z e = a) :=
          filter_congr (fun e he => by rw [hold e he])
        rw [filter_insert,hf',hs]
        by_cases h : w = a
        · subst a
          rw [ite_eq_left rfl,card_insert_of_notMem (fun he => hf (mem_filter.mp he).1)]
          have hlt : (S.filter fun e => z e = w).card < T := by simpa [capped,not_le] using hwcap
          omega
        · rw [ite_eq_right h]; exact hcap a
  obtain ⟨z,hz,hpair,_⟩ := hpartial L Subset.rfl
  exact ⟨fun f => z f.val,fun f => hz f.val f.property,
    fun f g h => hpair f.property g.property (fun he => h (Subtype.ext he))⟩

end
end DLP.Round16

#print axioms DLP.Round16.deterministic_reserve_cover
