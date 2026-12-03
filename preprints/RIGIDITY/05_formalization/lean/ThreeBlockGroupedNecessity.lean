import ThreeBlockGroupedCertificate

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C I : Type} [Fintype V] [Fintype C] {cell : V → C}

/-- Any decomposition produces the grouped certificate. The hypothesis
on faces expresses that admissibility is constant on a triangle type. -/
theorem placement_grouped_from_decomposition {C I : Type} [Fintype C] :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (G : Host V I) (F : Set (Multiset I))
      (cell : V → C) (adj : C → C → Bool) (named : Finset C)
      (hNoLoop : ∀ x, adj x x = false)
      (hAdj : ∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true)
      (hType : ∀ T U : Finset V, IsAllowed G F T → U.card = 3 →
        T.image cell = U.image cell → IsAllowed G F U)
      (D : Finset (Finset V)) (_ : IsDecomposition G F (edges G) D) (b b' : ℕ)
      (_ : ∀ j, (recordTypeFaces cell D j).card < b ∨ b' ≤ (recordTypeFaces cell D j).card),
      Nonempty (PlacementGroupedCertificate G F cell adj named
        ((3*b*Fintype.card (Finset C)+1)*B) b b') := by
  obtain ⟨B,hB⟩ := record_certificate_of_decomposition (C := C) (I := I)
  refine ⟨B,?_⟩
  intro V _ G F cell adj named hNoLoop hAdj hType D hD b b' hGap
  obtain ⟨A,hNonneg,hSupport,hWidth,hFrozen,hRow,hColumn,hCard⟩ :=
    hB G F D hD cell adj hNoLoop hAdj b
  let p (j : Finset C) := (recordTypeFaces cell D j).card
  let W := (3*b*Fintype.card (Finset C)+1)*B
  let diagram := recordTinyFaces cell D b
  let marked := placementMarkedVertices cell named diagram
  let pool (c : C) := univ.filter (fun v : V => cell v = c ∧ v ∉ marked)
  let rows (c : C) := (pool c).image A.degrees
  let count (c : C) (r : ↥(rows c)) := ((pool c).filter (fun v => A.degrees v = r)).card
  have hPool (c : C) : pool c = recordCell cell c \ marked := by
    ext v
    simp [pool,recordCell]
  have hFixedCell (c : C) : marked.filter (fun v => cell v = c) = recordCell cell c ∩ marked := by
    ext v
    simp [recordCell,and_comm]
  have hDsub : diagram ⊆ D := filter_subset _ _
  have hTiny (j : Finset C) (hj : p j < b) :
      recordTypeFaces cell diagram j = recordTypeFaces cell D j := by
    ext T
    constructor
    · intro h
      exact mem_filter.mpr ⟨hDsub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨hT,hj'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hT,by simpa only [hj'] using hj⟩,hj'⟩
  have hPresent (j : Finset C) (hj : 0 < p j) : ∃ T ∈ D, T.image cell = j := by
    obtain ⟨T,hT⟩ := card_pos.mp hj
    exact ⟨T,(mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
  have hZero (v : V) (j : Finset C) (hj : p j = 0) : A.degrees v j = 0 := by
    by_cases hv : cell v ∈ j
    · have hs := sum_eq_zero_iff_of_nonneg
        (fun u (_ : u ∈ recordCell cell (cell v)) => hNonneg u j)
      exact (hs.mp ((hColumn (cell v) j hv).trans (by exact_mod_cast hj))) v (by simp [recordCell])
    · exact hSupport v j hv
  have hValid (v : V) : placementValidRow cell adj p W (cell v) (A.degrees v) := by
    refine ⟨hNonneg v,(fun j hj => hj.elim (hSupport v j) (hZero v j)),?_,?_⟩
    · intro j hj
      simpa only [recordTypeCenter,ite_eq_left hj] using hWidth v j
    · intro c
      by_cases he : adj (cell v) c = true
      · rw [if_pos he,← hRow v c he]
        simp only [placementPositiveTypes,sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hv : cell v ∈ j
        · by_cases hj : 0 < p j
          · simp [recordTriangleThrough,hj,hv,and_comm]
          · have hz := hZero v j (Nat.eq_zero_of_not_pos hj)
            simp [hz]
        · simp [hSupport v j hv]
      · rw [if_neg he]
        apply sum_eq_zero
        intro j hj
        by_cases hc : c ∈ j ∧ cell v ≠ c
        · rw [if_pos hc]
          by_cases hv : cell v ∈ j
          · exfalso
            obtain ⟨T,hT,hImage⟩ := hPresent j (mem_filter.mp hj).2
            obtain ⟨u,hu,hu'⟩ := mem_image.mp (hImage.symm ▸ hv)
            obtain ⟨w,hw,hw'⟩ := mem_image.mp (hImage.symm ▸ hc.1)
            have hne : u ≠ w := fun e => hc.2 (hu'.symm.trans (e ▸ hw'))
            have hadj := (hAdj u w).mp ((hD.1 T hT).2.1 u hu w hw hne)
            exact he (hu' ▸ hw' ▸ hadj)
          · exact hSupport v j hv
        · rw [if_neg hc]
  have hUnmarked (v : V) (hv : v ∉ marked) (j : Finset C) (hj : p j < b) : A.degrees v j = 0 := by
    exact (hFrozen v j hj).trans (placement_zero_diagram_degree hv j)
  refine ⟨⟨p,diagram,A.degrees,rows,count,?_,?_,hGap,?_,?_,?_,
    fun v _ => hValid v, (fun v _ j hj => hFrozen v j hj),?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    obtain ⟨T,hT,rfl⟩ := hPresent j (mem_filter.mp hj).2
    rw [card_image_of_injOn (record_triangle_cell_injective hNoLoop hAdj (hD.1 T hT))]
    exact (hD.1 T hT).1
  · intro j hj T ht he
    obtain ⟨U,hU,hImage⟩ := hPresent j (mem_filter.mp hj).2
    exact hType U T (hD.1 U hU) ht (hImage.trans he.symm)
  · exact ⟨fun T ht => hD.1 T (hDsub ht),fun _ ht _ hu he => hD.2.1 (hDsub ht) (hDsub hu) he,rfl⟩
  · intro T ht
    exact ⟨card_pos.mpr ⟨T,mem_filter.mpr ⟨hDsub ht,rfl⟩⟩,(mem_filter.mp ht).2⟩
  · intro j hj
    exact congrArg Finset.card (hTiny j hj)
  · intro c r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    simpa only [(mem_filter.mp hv).2.1] using hValid v
  · intro c r hr j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    exact hUnmarked v (mem_filter.mp hv).2.2 j hj
  · intro c
    change ((pool c).image A.degrees).card ≤ _
    rw [hPool]
    exact hCard c marked
  · intro c
    change (∑ r : ↥(rows c), count c r) = (pool c).card
    rw [Finset.univ_eq_attach]
    change (∑ r ∈ (rows c).attach, ((pool c).filter (fun v => A.degrees v = r.1)).card) = _
    rw [sum_attach (f := fun r => ((pool c).filter (fun v => A.degrees v = r)).card)]
    exact (card_eq_sum_card_fiberwise (s := pool c) (t := rows c)
      (f := A.degrees) (fun v hv => mem_image_of_mem _ hv)).symm
  · intro c j hc
    rw [hFixedCell]
    have h := record_grouped_cell_sum (recordCell cell c) marked A.degrees (fun r => r j)
    rw [← hPool c] at h
    have hsub : (∑ r : ↥(rows c), (count c r : ℤ)*r.1 j) =
        ∑ r ∈ rows c, (((pool c).filter (fun v => A.degrees v = r)).card : ℤ)*r j := by
      rw [Finset.univ_eq_attach]
      exact sum_attach (rows c) (fun r : Finset C → ℤ =>
        (((pool c).filter (fun v => A.degrees v = r)).card : ℤ)*r j)
    rw [hsub]
    convert h.trans (hColumn c j hc) using 2
    apply sum_congr (by ext r; simp only [rows,mem_image])
    intro r _
    apply congrArg (fun n : ℕ => (n : ℤ)*r j)
    apply congrArg Finset.card
    ext v
    simp only [mem_filter]

#print axioms placement_grouped_from_decomposition

end

end DLP.PaperC
