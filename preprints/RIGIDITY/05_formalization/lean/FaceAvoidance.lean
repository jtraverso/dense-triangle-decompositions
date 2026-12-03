import PaperAIntegralTriangleDecomposition
import ExtensionLemmas
import Mathlib.Tactic
import Mathlib.GroupTheory.Index

namespace DenseTriangleExtensions
open DLP DLP.ComplexIncidence DLP.OptimizedAnalytic DLP.Round14 Finset TypedTriangle
open Classical

private abbrev permitted {V : Type} [Fintype V] (C : Complex V) :=
  lattice (TypedEncoding.host C) (TypedEncoding.types C)

/-- Apply inside the ordinary lattice to compare two sets of allowed faces. -/
theorem stable_index_two {A : Type*} [AddGroup A] {N L : AddSubgroup A}
    (sub : N ≤ L) (two : L.index = 2) (pos : 0 < N.index) (small : N.index ≤ 2) :
    N = L := by
  have tower := AddSubgroup.relIndex_mul_index sub
  rw [two] at tower
  exact le_antisymm sub (AddSubgroup.relIndex_eq_one.mp (by omega))

/-- Equality on the ordinary lattice determines the odd-edge pattern
of an ambient mod-four lift. Take x to be each unit vector in turn. -/
theorem lift_parity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p q : (↥G.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4)
    (agree : ∀ x ∈ DLP.Round15.arithmeticEdgeLattice G, p x = q x)
    (x : ↥G.edgeFinset → ℤ) : (p x).val % 2 = (q x).val % 2 := by
  have same := agree _ (DLP.Round15.six_smul_mem_arithmeticEdgeLattice G x)
  rw [map_smul,map_smul] at same
  exact (show ∀ a b : ZMod 4, (6:ℤ) • a = (6:ℤ) • b →
    a.val % 2 = b.val % 2 by decide) _ _ same

private theorem restricted_mono {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) {S U : Finset (Face C)} (h : S ⊆ U) :
    permitted (restrict C S) ≤ permitted (restrict C U) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ((TypedEncoding.isAllowed_iff _ _).mp hT)
  exact Submodule.subset_span ⟨t.val,(TypedEncoding.isAllowed_iff _ _).mpr
    ((mem_restrict_face C U t).mpr (h ht)),rfl⟩

private theorem difference_of_outside {V : Type} [Fintype V] (J : Complex V)
    (finite : Finite (LatticeQuotient J)) (size : Nat.card (LatticeQuotient J) ≤ 2)
    {f g : Sym2 V → ℤ} (hf : f ∈ DLP.Trades.faceLattice (J.graph.cliqueFinset 3))
    (hg : g ∈ DLP.Trades.faceLattice (J.graph.cliqueFinset 3))
    (nf : f ∉ permitted J) (ng : g ∉ permitted J) : f-g ∈ permitted J := by
  let B := DLP.Trades.faceLattice (J.graph.cliqueFinset 3)
  let L := (permitted J).comap B.subtype
  let x : B := ⟨f,hf⟩
  let y : B := ⟨g,hg⟩
  let _ : Finite (B ⧸ L) := finite
  let _ := Fintype.ofFinite (B ⧸ L)
  have bound : Fintype.card (B ⧸ L) ≤ 2 := by rw [← Nat.card_eq_fintype_card]; exact size
  have nx : L.mkQ x ≠ 0 := fun h => nf ((Submodule.Quotient.mk_eq_zero L).mp h)
  have ny : L.mkQ y ≠ 0 := fun h => ng ((Submodule.Quotient.mk_eq_zero L).mp h)
  have eq : L.mkQ x = L.mkQ y := nonzero_unique bound nx ny
  have zero : L.mkQ (x-y) = 0 := by rw [map_sub,eq,sub_self]
  exact (Submodule.Quotient.mk_eq_zero L).mp zero

set_option maxHeartbeats 500000 in
/-- Keep a given set S of faces and restore at most one more. The result is
an actual exact design of the restored host. Density and compatibility are
the original Paper A hypotheses plus the local face deletion budget. -/
theorem avoid_all_but_one (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (S : Finset (Face C)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁/alpha+d₂/beta ≤ 1-σ →
      (∀ e, (Diffuse.deletedCount (incidence C) S e : ℝ) ≤ (beta*σ/2)*C.order) →
      ind (edges (TypedEncoding.host C)) ∈ permitted C →
      ∃ U : Finset (Face C), S ⊆ U ∧ (U \ S).card ≤ 1 ∧
        ∃ D, IsDecomposition (TypedEncoding.host (restrict C U))
          (TypedEncoding.types (restrict C U)) (edges (TypedEncoding.host C)) D := by
  classical
  obtain ⟨N,hA⟩ := paperA_integral_triangle_decomposition (σ/2) (by positivity)
  refine ⟨N,?_⟩
  intro n C S d₁ d₂ hn hd h₁ h₂ hreg hbud hfull
  let δ := beta*σ/2
  have hbeta : 0 < beta := by norm_num [beta]
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have scaled : δ/beta = σ/2 := by dsimp [δ]; field_simp
  have hreg' : d₁/alpha+(d₂+δ)/beta ≤ 1-σ/2 := by rw [add_div,scaled]; linarith
  have dense (U : Finset (Face C)) (hSU : S ⊆ U) : (restrict C U).Dense d₁ (d₂+δ) := by
    apply dense_restrict C hd U
    intro e
    refine le_trans ?_ (hbud e)
    exact_mod_cast (show Diffuse.deletedCount (incidence C) U e ≤
        Diffuse.deletedCount (incidence C) S e from by
      unfold Diffuse.deletedCount
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
      exact ⟨ht.1,fun h => ht.2 (hSU h)⟩)
  let J := restrict C S
  let b := ind (edges (TypedEncoding.host C))
  have endp := hA n J hn (dense S (by rfl)) h₁ (add_nonneg h₂ hδ) hreg'
  by_cases hb : b ∈ permitted J
  · exact ⟨S,by rfl,by simp,endp.2.2.mpr hb⟩
  have outside : ∃ T : Face C, ind (triEdges T.val) ∉ permitted J := by
    by_contra! all
    have le : permitted C ≤ permitted J := by
      apply Submodule.span_le.mpr
      rintro _ ⟨T,hT,rfl⟩
      exact all ⟨T,(TypedEncoding.isAllowed_iff C T).mp hT⟩
    exact hb (le hfull)
  obtain ⟨T,hT⟩ := outside
  have gfull : ind (triEdges T.val) ∈ permitted C := Submodule.subset_span
    ⟨T.val,(TypedEncoding.isAllowed_iff C _).mpr T.property,rfl⟩
  have diff := difference_of_outside J endp.1.1 endp.1.2
    (permitted_lattice_le_ordinary C hfull) (permitted_lattice_le_ordinary C gfull) hb hT
  let U := insert T S
  have hSU : S ⊆ U := Finset.subset_insert _ _
  have hy : ind (triEdges T.val) ∈ permitted (restrict C U) := by
    exact Submodule.subset_span ⟨T.val,(TypedEncoding.isAllowed_iff _ _).mpr
      ((mem_restrict_face C U T).mpr (Finset.mem_insert_self _ _)),rfl⟩
  have hbU : b ∈ permitted (restrict C U) := by
    simpa only [sub_add_cancel] using
      (permitted (restrict C U)).add_mem (restricted_mono C hSU diff) hy
  refine ⟨U,hSU,?_,(hA n _ hn (dense U hSU) h₁ (add_nonneg h₂ hδ) hreg').2.2.mpr hbU⟩
  apply (Finset.card_le_card (show U \ S ⊆ {T} from ?_)).trans (by simp)
  intro t ht
  exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (Finset.mem_sdiff.mp ht).1).resolve_right
    (Finset.mem_sdiff.mp ht).2)

end DenseTriangleExtensions
#print axioms DenseTriangleExtensions.avoid_all_but_one
#print axioms DenseTriangleExtensions.lift_parity
#print axioms DenseTriangleExtensions.stable_index_two
