import ThreeBlockReserveSeedCorrection
import ThreeBlockReserveRepairCaps

namespace DLP.PaperC

open Finset
open scoped Classical

/-- On a comparable pair, the repair hypotheses use only the order,
the number of labels, and three observable properties of the seed.
The output changes at most twice n / M entries incident with a vertex. -/
theorem reserve_correct_pair_with_caps {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (raw : R → C → Option L) (rowTarget : R → L → ℤ) (colTarget : C → L → ℤ)
    (n M : ℕ) (hk : 0 < Fintype.card L) (hM : Fintype.card L ≤ M)
    (hm : Fintype.card R ≤ n) (hN : Fintype.card C ≤ n)
    (hLarge : 256 * Fintype.card L * M^3 ≤ n)
    (hRow : ∀ r, ∑ l, rowTarget r l = ∑ l, reserveRowCount raw r l)
    (hCol : ∀ c, ∑ l, colTarget c l = ∑ l, reserveColumnCount raw c l)
    (hTotal : ∀ l, ∑ r, rowTarget r l = ∑ c, colTarget c l)
    (hLower : ∀ c l, (↑(n/M : ℕ) : ℤ) ≤ colTarget c l)
    (hSeedCol : ∀ c, reserveRowExcess (fun c r => raw r c) colTarget c ≤
      n / (256 * Fintype.card L * M^3))
    (hSeedRow : ∀ r, reserveRowExcess raw rowTarget r ≤ n / (256 * Fintype.card L * M^3))
    (hRawWitness : ∀ (S : Finset R) (kind : R → L), S.Nonempty → S.card ≤ Fintype.card L →
      4 * (n/M) ≤ (reserveWitnessColumns raw S kind).card) :
    ∃ A : R → C → Option L,
      (∀ r c, (A r c).isSome = (raw r c).isSome) ∧
      (∀ c l, reserveColumnCount A c l = colTarget c l) ∧
      (∀ r l, reserveRowCount A r l = rowTarget r l) ∧
      (∀ r, (univ.filter (fun c => A r c ≠ raw r c)).card ≤ 2*(n/M)) ∧
      (∀ c, (univ.filter (fun r => A r c ≠ raw r c)).card ≤ 2*(n/M)) := by
  obtain ⟨a,u,r,v,ha,_,hR,hPre,hLoss,hFinal,hSlack,hu,hv,hn⟩ :=
    reserve_repair_caps n (Fintype.card R) (Fintype.card C) (Fintype.card L) M hk hM hm hN hLarge
  have hDivide : v ≤ n/M := (Nat.le_div_iff_mul_le (hk.trans_le hM)).2 hn
  subst a
  obtain ⟨A,hSup,hCols,hRows,hChangesR,hChangesC⟩ :=
    reserve_correct_approximate_pair raw rowTarget colTarget u
      (n / (256 * Fintype.card L * M^3)) r v v v (4*v) (2*v)
      hRow hCol hTotal (fun c l => le_trans (by exact_mod_cast hDivide) (hLower c l))
      hSeedCol (fun x => (Nat.add_le_add_right (hSeedRow x) _).trans hR)
      hPre (fun S kind hS hSize => (Nat.mul_le_mul_left _ hDivide).trans (hRawWitness S kind hS hSize))
      hLoss hFinal hSlack
  exact ⟨A,hSup,hCols,hRows,fun x => ((hChangesR x).trans hu).trans (Nat.mul_le_mul_left _ hDivide),
    fun x => ((hChangesC x).trans hv).trans (Nat.mul_le_mul_left _ hDivide)⟩

#print axioms reserve_correct_pair_with_caps

end DLP.PaperC
