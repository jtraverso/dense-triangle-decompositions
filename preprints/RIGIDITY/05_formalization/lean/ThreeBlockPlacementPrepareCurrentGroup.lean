import ThreeBlockPlacementCurrentPair
import ThreeBlockPlacementGroupGap
import ThreeBlockPlacementLabelCutSchedule

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

universe uV uC uJ uI

set_option maxHeartbeats 1800000 in
/-- Choose the schedule before the host and use one of its cuts for
every pair of the actual group. Each prepared input satisfies the
sampling tolerance and order threshold of that cut. -/
theorem placement_prepare_current_group (q pairBound : ℕ) (hq : 0 < q)
    {η γMax W F₀ B : ℝ} (hW : 0 ≤ W) (hF₀ : 0 ≤ F₀)
    (hB : (16*(q : ℝ)+1)*((q : ℝ)*W+1) ≤ B)
    (hMax : 0 < γMax) (hMaxCap : γMax ≤ 1/(2*(q : ℝ)))
    (δ : ℝ → ℝ) (sampleN : ℝ → ℕ) (hδ : ∀ x, 0 < x → x ≤ γMax → 0 < δ x) :
    ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0, ∃ N₀ : ℕ,
      ∀ {V : Type uV} {C : Type uC} {J : Type uJ} {I : Type uI}
        [Fintype V] [LinearOrder C] [Fintype J] {cell : V → C},
        Fintype.card J ≤ q → ∀ n : ℕ, N₀ ≤ n →
        ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
          (demand : J → PlacementDemand cell) (bulk : J → Prop)
          (pairs : Finset (C × C)) (ordered : ∀ p ∈ pairs, p.1 < p.2)
          (hTypes : ∀ p : pairs, (placementPairTypes demand p.1.1 p.1.2).Nonempty)
          (hLoad : ∀ u z, placementDirectedDegree cell (edges H \ used) u z =
            ∑ i, (demand i).directedLoad u z) (E ε τ m : ℝ),
          let ledger (p : pairs) := placement_sampling_pair_ledger demand bulk (edges H \ used)
            p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad
          let R := B*(E+F₀+W+1)
          let L := E+F₀+q*(R+τ*m+W)
          pairs.card ≤ pairBound →
          (∀ i, (demand i).Allows H F) →
          (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
          0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ τ → τ ≤ τ₀ → m₀ ≤ m → E ≤ ε*m →
          (∀ p : pairs, let X := Fintype.card (ReserveFibre cell p.1.1)
            let Y := Fintype.card (ReserveFibre cell p.1.2)
            m ≤ (X : ℝ) ∧ X ≤ Y ∧ η*n ≤ (X : ℝ) ∧ η*n ≤ (Y : ℝ) ∧ Y ≤ n) →
          (∀ p : pairs,
            (∀ u : ReserveFibre cell p.1.1, (placementDirectedDegree cell used u.1 p.1.2 : ℝ) ≤ L) ∧
            (∀ v : ReserveFibre cell p.1.2, (placementDirectedDegree cell used v.1 p.1.1 : ℝ) ≤ L)) →
          (∀ p : pairs, ∀ i ∈ placementPairTypes demand p.1.1 p.1.2, ¬ bulk i →
            R*Fintype.card (ReserveFibre cell p.1.1) ≤ (demand i).count) →
          (∀ p : pairs, ∀ l : (ledger p).labels, l.1 = none → γMax ≤ (ledger p).base l) →
          (∀ i u, (demand i).Contains (cell u) →
            |((demand i).degree u : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell (cell u))| ≤ W) →
          ∃ γ : ℝ, 0 < γ ∧ γ ≤ γMax ∧ sampleN γ ≤ n ∧
            ∀ p : pairs, ∃ P : ReservePreparedPair (ledger p)
              (placementFibreHoles used p.1.1 p.1.2) γ, P.input.Bounds n η γ (δ γ) := by
  let K := (q : ℝ)*W
  let Bₛ := 16*(q : ℝ)+1
  have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK₀ : 0 ≤ K := mul_nonneg hq' hW
  have hBₛ : 1 ≤ Bₛ := by dsimp only [Bₛ]; linarith only [hq']
  have hK₁ : 1 ≤ K+1 := by linarith only [hK₀]
  have hB' : 1 ≤ B := (one_le_mul_of_one_le_of_one_le hBₛ hK₁).trans hB
  let r := pairBound*q+1
  have hFin : Nonempty (Fin r) := ⟨⟨0,Nat.zero_lt_succ _⟩⟩
  have hUniv : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr hFin
  obtain ⟨a,α,mCut,ha,haRange,hmCut,hMargins⟩ :=
    placement_choose_label_cut_schedule q r hq (K := K) hMax δ hδ
  have hLocal (i : Fin r) := placement_prepare_current_pairs_from_records.{uV,uC,uJ,uI} q
    (W := W) (F₀ := F₀) (B := B) (α := α i) (γ := a i) (η := η)
    (δ := δ (a i)) (τLabel := a (i.1+1)) hq hW hF₀ hB' (hMargins i i.isLt).1
    (hMargins i i.isLt).2.1 ((haRange i).2.trans hMaxCap) hBₛ (haRange (i.1+1)).1.le
  choose εPair hεPair τPair hτPair mPair hmPair hPrepare using hLocal
  let ε₀ := (univ : Finset (Fin r)).inf' hUniv εPair
  let τ₀ := (univ : Finset (Fin r)).inf' hUniv τPair
  let m₀ := max mCut ((univ : Finset (Fin r)).sup' hUniv mPair)
  let N₀ := (univ : Finset (Fin r)).sup (fun i => sampleN (a i))
  have hεPos : 0 < ε₀ := by simpa only [ε₀,lt_inf'_iff] using (fun i (_ : i ∈ univ) => hεPair i)
  have hτPos : 0 < τ₀ := by simpa only [τ₀,lt_inf'_iff] using (fun i (_ : i ∈ univ) => hτPair i)
  refine ⟨ε₀,hεPos,τ₀,hτPos,
    m₀,hmCut.trans_le (le_max_left _ _),N₀,?_⟩
  intro V C J I _ _ _ cell hJ n hn H F used demand bulk pairs ordered hTypes hLoad E ε τ m ledger R L
    hP hAllows hNonempty hE hε hε₀ hτ hτ₀ hm hEarlier hSizes hHoles hHigh hReserve hWidth
  have hLabels (p : pairs) : Fintype.card (ledger p).labels ≤ q := by
    rw [Fintype.card_coe]
    change (@Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
      (placementPairTypes demand p.1.1 p.1.2)).card ≤ _
    rw [placement_reserve_image_classical]
    exact (card_image_le.trans (card_le_univ _)).trans hJ
  obtain ⟨k,hk,hGap⟩ := reserve_classify_group_rates (univ : Finset pairs)
    (fun p => (univ : Finset (ledger p).labels)) (fun p l => (ledger p).base l) q
    (fun p _ => by simpa only [card_univ] using hLabels p) a ha
  have hk' : k < r := hk.trans_le (by
    simpa only [card_univ,Fintype.card_coe,r] using Nat.add_le_add_right (Nat.mul_le_mul_right q hP) 1)
  let i : Fin r := ⟨k,hk'⟩
  have hSmall : mPair i ≤ m := ((le_sup' mPair (mem_univ i)).trans (le_max_right _ _)).trans hm
  have hτ' : τ ≤ τPair i := hτ₀.trans (inf'_le τPair (mem_univ i))
  have hε' : ε ≤ εPair i := hε₀.trans (inf'_le εPair (mem_univ i))
  have hN : sampleN (a i) ≤ n := (le_sup (f := fun j : Fin r => sampleN (a j)) (mem_univ i)).trans hn
  have hLargeR : Bₛ*(K+1) ≤ R := hB.trans (by
    dsimp only [R]
    calc B = B*1 := (mul_one B).symm
      _ ≤ B*(E+F₀+W+1) := mul_le_mul_of_nonneg_left (by linarith only [hE,hF₀,hW])
        (zero_le_one.trans hB'))
  refine ⟨a i,(haRange i).1,(haRange i).2,hN,?_⟩
  intro p
  obtain ⟨hX,hXY,hηX,hηY,hYn⟩ := hSizes p
  have hCutX : mCut ≤ (Fintype.card (ReserveFibre cell p.1.1) : ℝ) :=
    ((le_max_left _ _).trans hm).trans hX
  obtain ⟨hK,hError,hSwitch⟩ := (hMargins k hk').2.2 _ hCutX
  have hXn : (Fintype.card (ReserveFibre cell p.1.1) : ℝ) ≤ n := Nat.cast_le.mpr (hXY.trans hYn)
  have hWidthPair (j : J) (u : V) (x : C) (hu : cell u = x) (hx : (demand j).Contains x) :
      |((demand j).degree u : ℝ)-(demand j).count/Fintype.card (ReserveFibre cell x)| ≤ W := by
    subst x
    exact hWidth j u hx
  exact hPrepare i hJ n H F used demand bulk p.1.1 p.1.2 (ordered _ p.2).ne E ε τ m (hTypes p) hLoad
    hAllows hNonempty hE hε hε' hτ hτ' hSmall hX hXY hηX hηY hYn hEarlier hLargeR
    (hK.trans (mul_le_mul_of_nonneg_left hXn (hδ _ (haRange k).1 (haRange k).2).le))
    (hHoles p).1 (hHoles p).2 (hHigh p)
    (fun l hl => (haRange k).2.trans (hReserve p l hl))
    (fun l => hGap p (mem_univ _) l (mem_univ _))
    (fun j hj u => hWidthPair j u.1 _ u.2 (placement_mem_pair_types _ _ _ _ |>.mp hj).1)
    (fun j hj v => hWidthPair j v.1 _ v.2 (placement_mem_pair_types _ _ _ _ |>.mp hj).2)
    hError hSwitch

#print axioms placement_prepare_current_group

end

end DLP.PaperC
