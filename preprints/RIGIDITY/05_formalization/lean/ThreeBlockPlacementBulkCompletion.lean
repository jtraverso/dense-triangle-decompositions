import ThreeBlockPlacementBulkGeometry
import ThreeBlockPlacementBulkPhysical
import ThreeBlockReserveGeometricCompletion

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {C J : Type} [Fintype C] [LinearOrder C] [Fintype J]

private def placement_bulk_complete_host (X : C → Type) : Host (Sigma X) C :=
  ⟨⊤,Sigma.fst⟩

private theorem placement_classical_insert {V : Type} (u : V) (S : Finset V) (d : DecidableEq V) :
    @Insert.insert V (Finset V) (@Finset.instInsert V d) u S =
      @Insert.insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u S := by
  ext v
  simp only [mem_insert]

private theorem placement_bulk_template (X : C → Type) [∀ x, Fintype (X x)]
    [DecidableEq (Sigma X)]
    (demand : J → PlacementDemand (Sigma.fst : Sigma X → C)) (bulk : J → Prop)
    (x y z : C) (a : X x) (b : X y) (c : X z) :
    IsAllowed (placement_bulk_complete_host X) (placementBulkFaces demand bulk)
      {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} ↔ ({x,y,z} : Multiset C) ∈ placementBulkFaces demand bulk := by
  simp only [placement_classical_insert]
  constructor
  · intro h
    exact (reserve_allowed_data h).2.2.2
  · intro h
    obtain ⟨hxy,hxz,hyz⟩ := SupportsPair.of_triple h
    have hn (a b : C) (h : SupportsPair (placementBulkFaces demand bulk) a b) : a ≠ b :=
      ((placement_bulk_supports_pair demand bulk a b).mp h).1
    apply reserve_labelled_triple
    · exact fun he => hn x y hxy (congrArg Sigma.fst he)
    · exact fun he => hn x z hxz (congrArg Sigma.fst he)
    · exact fun he => hn y z hyz (congrArg Sigma.fst he)
    · exact h

private theorem placement_bulk_swap_ends (x y z : C) :
    ({x,y,z} : Multiset C) = {x,z,y} :=
  congrArg (Multiset.cons x) (Multiset.cons_swap y z 0)

set_option maxHeartbeats 1500000 in
/-- Complete the sampled internal reserve once its distinguished
labels have been identified. The certificate records give both the
physical lattice witness and the quotient masses for the starting
load calculation. -/
theorem placement_complete_sampled_bulk {L : Type}
    (F : Set (Multiset C)) (label : L) {η γ θ : ℝ}
    (hη : 0 < η ∧ η ≤ 1) (hγ : 0 < γ ∧ γ ≤ 1) (hθ : 0 < θ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      ∀ {K : Type} [Fintype K] (X : C → Type) [∀ x, Fintype (X x)] [∀ x, Nonempty (X x)]
      {pairs : Finset (C × C)}
      (G : ReserveGroupLedger (Sigma.fst : Sigma X → C) pairs L) (A : G.Assignments)
      (demand : K → PlacementDemand (Sigma.fst : Sigma X → C)) (bulk : K → Prop),
      let H := G.reservedHost A (placementBulkPickLabel F label)
      let n := Fintype.card (Sigma X)
      0 < n → N ≤ n → (∀ x, η*n ≤ (Fintype.card (X x) : ℝ)) →
      placementBulkFaces demand bulk = F →
      (∀ i, bulk i → θ*(n : ℝ)^2 ≤ (demand i).count) →
      (∀ u b, placementDirectedDegree Sigma.fst (edges H) u b =
        ∑ i ∈ univ.filter bulk, (demand i).directedLoad u b) →
      (∀ x y, SupportsPair F x y → placementBulkPairMass demand bulk x y ≤
        (reserveCellVertices (Sigma.fst : Sigma X → C) x).card *
          (reserveCellVertices (Sigma.fst : Sigma X → C) y).card) →
      (∀ a b, a < b → SupportsPair F a b → (a,b) ∈ pairs) →
      (∀ p : pairs, SupportsPair F p.1.1 p.1.2 →
        ∃ k : (G.pair p).labels, k.1 = label ∧
          (G.pair p).base k = placementBulkDensity demand bulk p.1.1 p.1.2 ∧ γ ≤ (G.pair p).base k) →
      (∀ z (S : Finset (Sigma X)) (kind : Sigma X → L), S.card ≤ 8 → G.CellQuery z S kind →
        |((reserveQueryMatches (Sigma.fst : Sigma X → C) (G.assembled A) z S kind).card : ℝ) -
          ((reserveCellVertices (Sigma.fst : Sigma X → C) z).card : ℝ) *
            ∏ r ∈ S, G.baseOn r.1 z (kind r)| ≤
            ζ*(reserveCellVertices (Sigma.fst : Sigma X → C) z).card) →
      ∃ D, IsDecomposition H F (edges H) D := by
  obtain ⟨ζ,hζ,N,hComplete⟩ := reserve_complete_typical_scale F label hη hγ hθ
  refine ⟨ζ,hζ,N,?_⟩
  intro Kι _ X _ _ pairs G A demand bulk H n hn hN hSize hFaces hLower hDegree hCap hPairs hRead hTypical
  subst F
  let F := placementBulkFaces demand bulk
  let K := placement_bulk_complete_host X
  let P (x y z : C) := decide (({x,y,z} : Multiset C) ∈ F)
  let ρ := placementBulkDensity demand bulk
  let mass (x y z : C) : ℝ := (placementBulkQuotient demand bulk x y z : ℤ)
  have hSwap (x y z : C) : ({y,x,z} : Multiset C) = {x,y,z} := Multiset.cons_swap y x {z}
  have hPhys : IsPhysical K F (edges H) := by
    apply placement_bulk_physical_of_directed X (fun x => Classical.choice (inferInstance : Nonempty (X x)))
      K H F (fun x y z => ({x,y,z} : Multiset C) ∈ F) demand bulk
      (fun x y z => by rw [hSwap x y z])
      (fun x y z => by rw [placement_bulk_swap_ends x z y]) ?_ ?_ hDegree
    · intro x y z a b c
      simpa only [placement_classical_insert] using placement_bulk_template X demand bulk x y z a b c
    · intro i hi x y z ht
      exact ⟨i,hi,ht⟩
  have hCard (x : C) : 0 < (reserveCellVertices (Sigma.fst : Sigma X → C) x).card := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (X x))
    exact card_pos.mpr ⟨⟨x,a⟩,by simp [reserveCellVertices]⟩
  have hRho (x y : C) (hs : SupportsPair F x y) : γ ≤ ρ x y ∧ ρ x y ≤ 1 := by
    constructor
    · have hne := ((placement_bulk_supports_pair demand bulk x y).mp hs).1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨k,_,he,hk⟩ := hRead ⟨(x,y),hPairs x y hlt hs⟩ hs
        exact hk.trans_eq he
      · obtain ⟨k,_,he,hk⟩ := hRead ⟨(y,x),hPairs y x hlt hs.symm⟩ hs.symm
        exact hk.trans_eq (he.trans (placement_bulk_density_symm demand bulk x y))
    · unfold ρ placementBulkDensity
      have hx : (0 : ℝ) < (reserveCellVertices (Sigma.fst : Sigma X → C) x).card :=
        Nat.cast_pos.mpr (hCard x)
      have hy : (0 : ℝ) < (reserveCellVertices (Sigma.fst : Sigma X → C) y).card :=
        Nat.cast_pos.mpr (hCard y)
      apply (div_le_iff₀ (mul_pos hx hy)).mpr
      rw [one_mul]
      exact_mod_cast hCap x y hs
  have hMass (x y z : C) (ht : ({x,y,z} : Multiset C) ∈ F) :
      θ*(n : ℝ)^2 ≤ mass x y z ∧ mass x y z ≤ (n : ℝ)^2 := by
    obtain ⟨i,hi,he⟩ := ht
    have hs : SupportsPair F x y := ⟨z,i,hi,he⟩
    have hm₁ := placement_bulk_quotient_count_le demand bulk x y z i hi he
    have hm₂ : placementBulkQuotient demand bulk x y z ≤
        (placementBulkPairMass demand bulk x y : ℤ) := by
      rw [placementBulkPairMass,Nat.cast_sum]
      exact placement_bulk_quotient_le_pair demand bulk x y z
    dsimp only [mass]
    refine ⟨(hLower i hi).trans (by exact_mod_cast hm₁),?_⟩
    have hCardLe (x : C) : ((reserveCellVertices (Sigma.fst : Sigma X → C) x).card : ℝ) ≤ n :=
      Nat.cast_le.mpr (card_le_univ _)
    calc
      _ ≤ (placementBulkPairMass demand bulk x y : ℝ) := by exact_mod_cast hm₂
      _ ≤ ((reserveCellVertices Sigma.fst x).card : ℝ)*(reserveCellVertices Sigma.fst y).card :=
        by exact_mod_cast hCap x y hs
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul (hCardLe x) (hCardLe y) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine hComplete X G A (placementBulkPickLabel F label) K P ρ mass hn hN hSize ?_ ?_ ?_
    le_top rfl hPhys hRho (placement_bulk_density_symm demand bulk) ?_ ?_ hMass ?_ ?_ ?_ hTypical
  · intro x y z
    simp only [P,hSwap]
  · intro x y z
    simp only [P,placement_bulk_swap_ends x z y]
  · intro x y z a b c
    simpa only [P,decide_eq_true_eq,placement_classical_insert] using
      (placement_bulk_template X demand bulk x y z a b c)
  · intro x y z
    exact congrArg (fun t : ℤ => (t : ℝ)) (placement_bulk_quotient_swap demand bulk x y z)
  · intro x y z
    exact congrArg (fun t : ℤ => (t : ℝ))
      ((placement_bulk_quotient_swap_last demand bulk y x z).trans
        (placement_bulk_quotient_swap demand bulk x y z))
  · intro x y k hk
    exact ((placement_bulk_pick_label_some F label x y k).mp hk).1
  · intro x y hs
    exact placement_bulk_mass_total demand bulk x y hs (hCard x) (hCard y)
  · intro r z hs
    exact placement_bulk_single_query G label demand bulk hPairs
      (fun p hp => (hRead p hp).imp (fun _ hk => ⟨hk.1,hk.2.1⟩)) r z hs

#print axioms placement_complete_sampled_bulk

end

end DLP.PaperC
