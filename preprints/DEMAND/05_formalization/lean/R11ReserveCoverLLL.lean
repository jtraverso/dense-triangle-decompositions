module

public import R11CoverConflictBudget
public import R11TwoCoordinateLaw
public import R11PairEventCover

@[expose] public section

namespace DLP.Round11
open Finset Pseudorandom

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [Nonempty V]

set_option maxHeartbeats 2600000 in
/-- Conflict-free cover-down from a fixed reserve. If every residual
edge has at least `K` candidate apices and residual degrees are at most
`D`, the bound `K ≥ 32D` suffices for pairwise disjoint reserved sides. -/
theorem reserve_cover_lll (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e)
    (candidate : Sym2 V → Finset V) (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ f ∈ L, K ≤ (candidate f).card)
    (hside : ∀ f ∈ L, ∀ z ∈ candidate f, z ≠ u f ∧ z ≠ v f ∧ reserveSides (u f) (v f) z ⊆ X) :
    ∃ z : (↥L) → V, (∀ f, z f ∈ candidate f.val) ∧
      ∀ f g, f ≠ g → Disjoint (reserveSides (u f.val) (v f.val) (z f)) (reserveSides (u g.val) (v g.val) (z g)) := by
  let μ (f : Sym2 V) (a : V) : ℝ := if a ∈ candidate f then 1/((candidate f).card : ℝ) else 0
  let p (f : ↥L) := μ f.val
  let rel (f g : ↥L) (a b : V) :=
    ¬Disjoint (reserveSides (u f.val) (v f.val) a) (reserveSides (u g.val) (v g.val) b)
  have hcard (f : ↥L) : (0 : ℝ) < (candidate f.val).card := by
    exact_mod_cast hK.trans_le (hcand _ f.property)
  have hp : IsPMF p := by
    constructor
    · intro f a
      dsimp only [p,μ]
      split_ifs <;> positivity
    · intro f
      change (∑ a : V, if a ∈ candidate f.val then 1/((candidate f.val).card : ℝ) else 0) = 1
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      simp only [sum_const,nsmul_eq_mul]
      field_simp [(hcard f).ne']
  have hμ (f : Sym2 V) (hf : f ∈ L) (a : V) (ha : a ∈ candidate f) : μ f a ≤ 1/(K : ℝ) := by
    simp only [μ,ite_eq_left ha]
    exact one_div_le_one_div_of_le (by exact_mod_cast hK) (by exact_mod_cast hcand f hf)
  have hcond (f : ↥L) (a : V) (ha : 0 < p f a) :
      (∑ g ∈ (univ : Finset (↥L)).erase f, ∑ b, if rel f g a b then p g b else 0) ≤ 1/8 := by
    have ha' : a ∈ candidate f.val := by
      by_contra! hn
      simp [p,μ,hn] at ha
    have hS := hside f.val f.property a ha'
    let s (g : Sym2 V) := ∑ b ∈ candidate g,
      if ¬Disjoint (reserveSides (u f.val) (v f.val) a) (reserveSides (u g) (v g) b) then μ g b else 0
    have hsum (g : ↥L) : (∑ b, if rel f g a b then p g b else 0) = s g.val := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hb
      simp [p,μ,hb]
    have hpositive (g : ↥L) : 0 ≤ s g.val := by
      rw [← hsum g]
      exact sum_nonneg (fun b _ => by split_ifs; exacts [hp.1 _ _,le_rfl])
    calc
      _ = ∑ g ∈ (univ : Finset (↥L)).erase f, s g.val := sum_congr rfl (fun g _ => hsum g)
      _ ≤ ∑ g : ↥L, s g.val := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => hpositive g)
      _ = ∑ g ∈ L, s g := sum_attach L s
      _ ≤ 4*(D : ℝ)/K := cover_conditional_conflicts X L hXL u v hlabel candidate μ D
        (by exact_mod_cast hK) hdeg hμ hS.1 hS.2.1 hS.2.2
      _ ≤ 1/8 := by
        apply (div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)).mpr
        have h : 32*(D : ℝ) ≤ K := by exact_mod_cast hKD
        linarith only [h]
  have hindec (f g : ↥L) (a b : V) :
      @ite ℝ (rel f g a b) (Classical.propDecidable _) (p g b) 0 = (if rel f g a b then p g b else 0) :=
    congrArg (fun d : Decidable (rel f g a b) => @ite ℝ (rel f g a b) d (p g b) 0) (Subsingleton.elim _ _)
  have hinc := incident_probability_of_conditional hp rel (1/8) (by
    intro f a ha
    simp only [hindec]
    exact hcond f a ha)
  obtain ⟨z,hpos,hz⟩ := pair_conflict_free_choice hp rel (fun _ _ _ _ => not_congr disjoint_comm) hinc
  refine ⟨z,?_,?_⟩
  · intro f
    by_contra! hn
    have h := hpos f
    simp [p,μ,hn] at h
  · intro f g hfg
    exact not_not.mp (hz f g hfg)

end
end DLP.Round11

#print axioms DLP.Round11.reserve_cover_lll
