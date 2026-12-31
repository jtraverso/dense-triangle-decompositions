module

public import R10HostEntropyUpper
public import R10PhysicalGibbsLowerBound
public import R10CountingEntropyTransfer

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

set_option maxHeartbeats 2000000 in
/-- The finite upper bound for the physical designs, expressed as a
multiplicative inequality valid for all hosts with a diffuse exact
Gibbs optimizer, including empty fibers. -/
theorem physical_gibbs_count_upper (C : Complex V)
    (x : Face C → ℝ) (q : UnorderedEdge C → ℝ) {Q : ℝ} (hn : 0 < C.order)
    (hx : ∀ T, 0 < x T ∧ x T ≤ Q)
    (hload : ∀ e, ∑ T, unorderedMatrix C e T*x T = 1)
    (hg : ∀ T, Real.log (C.order*x T) = ∑ e, unorderedMatrix C e T*q e) :
    ((exactDesigns C).card : ℝ) ≤ Real.exp
      ((∑ T, Real.negMulLog (x T))+
        (C.graph.edgeFinset.card : ℝ)*((-2+Real.pi*Real.sqrt Q)/3)) := by
  let H := TypedEncoding.host C
  let ty := TypedEncoding.types C
  have hE : edges H = C.graph.edgeFinset := by
    ext e
    simp [H,TypedEncoding.host,TypedTriangle.edges,SimpleGraph.mem_edgeFinset]
  by_cases hne : (exactDesigns C).Nonempty
  · let S : Finset (HostDecomposition H ty) := univ
    let w (T : Finset V) := if h : T ∈ C.faces then x ⟨T,h⟩ else 0
    have heq (T : Face C) : w T.val = x T := by simp [w,T.property]
    have hS_card : S.card = (exactDesigns C).card := by
      let toDesign : HostDecomposition H ty ≃ {F : Finset (Finset V) // F ∈ exactDesigns C} :=
        { toFun := fun F => ⟨F.val,mem_filter.mpr ⟨mem_univ _,F.property⟩⟩
          invFun := fun F => ⟨F.val,(mem_filter.mp F.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact card_univ.trans ((Fintype.card_congr toDesign).trans (Fintype.card_coe _))
    have hS : S.Nonempty := card_pos.mp (hS_card.symm ▸ hne.card_pos)
    have hw (T : Finset V) : 0 ≤ w T := by
      unfold w
      split
      · exact (hx _).1.le
      · exact le_rfl
    have hAllowed (T : Finset V) : IsAllowed H ty T ↔ T ∈ C.faces :=
      TypedEncoding.isAllowed_iff C T
    have hcap (P : HostDecomposition H ty) (_ : P ∈ S) (T : Finset V) (hT : T ∈ P.val) :
        0 < w T ∧ w T ≤ Q := by
      have hT' := (hAllowed T).mp (P.property.1 T hT)
      rw [show w T = x ⟨T,hT'⟩ from heq ⟨T,hT'⟩]
      exact hx ⟨T,hT'⟩
    have hWeightLoad (e : Sym2 V) (he : e ∈ edges H) :
        (∑ T ∈ univ.filter (fun T : Finset V => IsAllowed H ty T ∧ e ∈ triEdges T), w T) ≤ 1 := by
      let f : UnorderedEdge C := ⟨e,hE ▸ he⟩
      rw [← hload f]
      have hcol (T : Face C) : unorderedMatrix C f T*x T = if e ∈ triEdges T.val then x T else 0 := by
        by_cases hp : e ∈ triEdges T.val <;> simp [unorderedMatrix,f,hp]
      simp only [hcol,← sum_filter]
      apply le_of_eq
      apply sum_bij (fun T hT => (⟨T,(hAllowed T).mp (mem_filter.mp hT).2.1⟩ : Face C))
      · intro T hT
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hT).2.2⟩
      · intro T _ U _ h
        exact congrArg Subtype.val h
      · intro T hT
        exact ⟨T.val,mem_filter.mpr ⟨mem_univ _,(hAllowed _).mpr T.property,(mem_filter.mp hT).2⟩,rfl⟩
      · intro T hT
        exact heq ⟨T,(hAllowed _).mp (mem_filter.mp hT).2.1⟩
    have hRaw (P : HostDecomposition H ty) (_ : P ∈ S) :
        (∑ T ∈ P.val, Real.log (w T)) = -(∑ T, Real.negMulLog (x T)) := by
      let U := univ.filter (fun T : Face C => T.val ∈ P.val)
      have hU (e : UnorderedEdge C) : ∑ T ∈ U, unorderedMatrix C e T = 1 := by
        have heEdge : e.val ∈ edges H := by rw [hE]; exact e.property
        obtain ⟨T,hT,he⟩ := P.property.exists_mem heEdge
        let u : Face C := ⟨T,(hAllowed _).mp (P.property.1 _ hT)⟩
        have hu : u ∈ U := mem_filter.mpr ⟨mem_univ _,hT⟩
        rw [sum_eq_single_of_mem u hu]
        · simp [unorderedMatrix,u,he]
        · intro τ hτ hne
          have hnot : e.val ∉ triEdges τ.val := fun h =>
            hne (Subtype.ext (P.property.unique (mem_filter.mp hτ).2 hT h he))
          simp [unorderedMatrix,hnot]
      have hsum : (∑ T ∈ P.val, Real.log (w T)) = ∑ T ∈ U, Real.log (x T) := by
        apply sum_bij (fun T hT => (⟨T,(hAllowed _).mp (P.property.1 _ hT)⟩ : Face C))
        · intro T hT
          exact mem_filter.mpr ⟨mem_univ _,hT⟩
        · intro T _ T' _ h
          exact congrArg Subtype.val h
        · intro T hT
          exact ⟨T.val,(mem_filter.mp hT).2,rfl⟩
        · intro T hT
          rw [← heq ⟨T,(hAllowed _).mp (P.property.1 _ hT)⟩]
      have hs := exact_cover_gibbs_score C x q U hn (fun T => (hx T).1) hload hU hg
      have hlog (T : Face C) := Real.log_mul hn.ne' (hx T).1.ne'
      rw [sum_congr rfl (fun T _ => hlog T),sum_add_distrib] at hs
      rw [hsum]
      simp only [sum_const,nsmul_eq_mul,mul_one] at hs
      have hnc : (U.card : ℝ) = (Fintype.card (UnorderedEdge C) : ℝ)/3 := by
        have h : (U.card : ℝ)*3 = (Fintype.card (UnorderedEdge C) : ℝ) := calc
          _ = ∑ T ∈ U, ∑ e, unorderedMatrix C e T := by
            simp only [unordered_column_sum,sum_const,nsmul_eq_mul]
          _ = ∑ e, ∑ T ∈ U, unorderedMatrix C e T := sum_comm
          _ = _ := by simp [hU]
        linarith only [h]
      rw [hnc] at hs
      linarith only [hs]
    have h := host_log_count_upper H ty S hS w hw hcap hWeightLoad hRaw
    rw [hS_card,hE] at h
    apply (Real.log_le_iff_le_exp (by exact_mod_cast hne.card_pos)).mp
    linarith only [h]
  · have hz := not_nonempty_iff_eq_empty.mp hne
    simp [hz,Real.exp_nonneg]

end
end DLP.R10

#print axioms DLP.R10.physical_gibbs_count_upper
