import ThreeBlockPlacementRectangularWords
import ThreeBlockReserveGroupTests

namespace DLP.PaperC

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Simultaneous windows for every bounded pattern of requested
labels on physical rows. The number of rows is at most the number of
columns, with no lower bound on their ratio. -/
theorem reserve_rectangular_pair_sample (k labels : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {R C L : Type*} [Fintype R] [Fintype C] [Fintype L],
      Fintype.card L ≤ labels → L → N₀ ≤ Fintype.card C →
      Fintype.card R ≤ Fintype.card C →
      ∀ (live : C → Finset R) (word : ∀ c, (↥(live c)) → L),
        letI : ∀ c, MeasurableSpace (Equiv.Perm (↥(live c))) := fun _ => ⊤
        ∃ A : R → C → Option L,
          (∀ r c, (A r c).isSome ↔ r ∈ live c) ∧
          (∀ c l, reserveColumnCount A c l = ((univ.filter (fun r => word c r = l)).card : ℤ)) ∧
          ∀ (S : Finset R) (kind : R → L), S.card ≤ k →
            |((univ.filter (fun c => ∀ r ∈ S, A r c = some (kind r))).card : ℝ) -
              ∑ c : C, (PMF.uniformOfFintype (Equiv.Perm (↥(live c)))).toMeasure.real
                {σ | ∀ r ∈ S, reserveColumnShuffle (word c) σ r = some (kind r)}| <
                ε*(Fintype.card C : ℝ) := by
  let K := Fintype.card Bool * (k+1) * labels^k
  obtain ⟨N,hN⟩ := reserve_sample_exact_column_words (K := (K : ℝ)) k hε
  refine ⟨N+1,?_⟩
  intro R C L _ _ _ hLabels fallback hSize hOrder live word
  let n := Fintype.card C
  let cell (_ : R) := false
  let tests := reserveGroupTests (L := L) cell k
  let test (q : Bool × Finset (R × L)) (_ : C) (A : R → Option L) :=
    ∀ r ∈ reserveGroupRoots q, A r = some (reserveGroupColor fallback q r)
  letI : Nonempty L := ⟨fallback⟩
  letI : ∀ c, MeasurableSpace (Equiv.Perm (↥(live c))) := fun _ => ⊤
  have hCard : (tests.card : ℝ) ≤ (K : ℝ)*(n : ℝ)^k := by
    have h := (reserve_group_test_bounds (L := L) cell (fun _ _ => True) k n
      hOrder (by omega) Fintype.card_pos).1
    exact_mod_cast h.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLabels _)))
  obtain ⟨A,hSupport,hCols,hTests⟩ := hN (by omega : N ≤ n) live word tests test hCard
  refine ⟨A,hSupport,hCols,?_⟩
  intro S kind hS
  let q := (true, S.image (fun r => (r,kind r)))
  obtain ⟨hq,hRoots⟩ := reserve_group_test_of_roots cell k true S kind hS (by simp [cell])
  have hColor (r : R) (hr : r ∈ S) : reserveGroupColor fallback q r = kind r :=
    reserve_group_query_color cell k fallback q hq (mem_image_of_mem _ hr)
  have hTest (c : C) (word' : R → Option L) :
      test q c word' ↔ ∀ r ∈ S, word' r = some (kind r) := by
    unfold test
    rw [hRoots]
    exact ⟨fun h r hr => hColor r hr ▸ h r hr,fun h r hr => (hColor r hr).symm ▸ h r hr⟩
  have hCounts : (@Finset.filter C (fun c => test q c (fun r => A r c))
      (fun _ => Classical.propDecidable _) univ) =
      univ.filter (fun c => ∀ r ∈ S, A r c = some (kind r)) := by
    ext c
    simpa only [mem_filter,mem_univ,true_and] using hTest c (fun r => A r c)
  have hEvent (c : C) : {σ | test q c (reserveColumnShuffle (word c) σ)} =
      {σ | ∀ r ∈ S, reserveColumnShuffle (word c) σ r = some (kind r)} :=
    Set.ext (fun σ => hTest c (reserveColumnShuffle (word c) σ))
  have h := hTests q hq
  rw [hCounts] at h
  simpa only [hEvent] using h

#print axioms reserve_rectangular_pair_sample

end

end DLP.PaperC
