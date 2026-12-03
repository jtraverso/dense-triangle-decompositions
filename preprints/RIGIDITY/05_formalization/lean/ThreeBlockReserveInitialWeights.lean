import ThreeBlockScaleEstimates
import ThreeBlockTemplatePhysical
import ThreeBlockReserveGeometry

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

/-- The typed common-neighbor counts give the initial weights and
the unordered edge-load estimate required by the scale correction. -/
theorem reserve_starting_weights_of_typical {V I : Type} [Fintype V] [Fintype I]
    (H : Host V I) (F : Set (Multiset I)) (size : I → ℝ) (density : I → I → ℝ)
    (mass : I → I → I → ℝ) {n η γ θ ζ : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hγ : 0 < γ) (hθ : 0 < θ) (hζ : 0 ≤ ζ)
    (hSize : ∀ x, η*n ≤ size x ∧ size x ≤ n)
    (hDensity : ∀ x y, SupportsPair F x y → γ ≤ density x y ∧ density x y ≤ 1)
    (hSym : ∀ x y, density y x = density x y)
    (hSwap : ∀ x y z, mass y x z = mass x y z)
    (hRotate : ∀ x y z, mass y z x = mass x y z)
    (hMass : ∀ x y z, ({x,y,z} : Multiset I) ∈ F → θ*n^2 ≤ mass x y z ∧ mass x y z ≤ n^2)
    (hPresent : ∀ u v, H.G.Adj u v → SupportsPair F (H.lab u) (H.lab v))
    (hTotal : ∀ x y, SupportsPair F x y →
      ∑ z ∈ (univ.filter (fun z => ({x,y,z} : Multiset I) ∈ F)), mass x y z =
        size x*size y*density x y)
    (hCount : ∀ u v z, H.G.Adj u v → ({H.lab u,H.lab v,z} : Multiset I) ∈ F →
      |(((univ : Finset V).filter (fun w => IsAllowed H F {u,v,w} ∧ H.lab w = z)).card : ℝ) -
        size z*density (H.lab u) z*density (H.lab v) z| ≤ ζ*size z) :
    ∃ w : Finset V → ℝ,
      (∀ T, IsAllowed H F T → θ/n ≤ w T ∧ w T ≤ (1/(η^3*γ^3))/n) ∧
      ∀ e ∈ H.G.edgeSet,
        |(∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) - 1| ≤ ζ/γ^2 := by
  let g (u v w : V) :=
    mass (H.lab u) (H.lab v) (H.lab w) /
      (size (H.lab u)*size (H.lab v)*size (H.lab w)*density (H.lab u) (H.lab v)*
        density (H.lab u) (H.lab w)*density (H.lab v) (H.lab w))
  have hs (u v w : V) : g v u w = g u v w := by
    dsimp [g]
    rw [hSwap,hSym (H.lab u) (H.lab v)]
    congr 1
    ring
  have hr (u v w : V) : g v w u = g u v w := by
    dsimp [g]
    rw [hRotate,hSym (H.lab u) (H.lab v),hSym (H.lab u) (H.lab w)]
    congr 1
    ring
  let w := templatePhysicalFaceWeight g
  have hRead {u v z : V} (h : IsAllowed H F {u,v,z}) : w {u,v,z} = g u v z :=
    templatePhysicalFaceWeight_apply g hs hr h.1
  refine ⟨w,?_,?_⟩
  · intro T hT
    obtain ⟨u,v,z,_,_,_,rfl⟩ := card_eq_three.mp hT.1
    obtain ⟨_,_,_,htype⟩ := reserve_allowed_data hT
    obtain ⟨hxy,hxz,hyz⟩ := SupportsPair.of_triple htype
    rw [hRead hT]
    exact reserve_starting_weight_bounds hn hη hγ hθ (hSize _) (hSize _) (hSize _)
      (hDensity _ _ hxy) (hDensity _ _ hxz) (hDensity _ _ hyz) (hMass _ _ _ htype)
  · intro e he
    revert he
    refine Sym2.inductionOn e ?_
    intro u v he
    have hadj : H.G.Adj u v := he
    have hxy : SupportsPair F (H.lab u) (H.lab v) := hPresent u v hadj
    let faces := (univ : Finset V).filter (fun z => IsAllowed H F {u,v,z})
    let types := (univ : Finset I).filter (fun z => ({H.lab u,H.lab v,z} : Multiset I) ∈ F)
    let b := size (H.lab u)*size (H.lab v)*density (H.lab u) (H.lab v)
    have hPos (x : I) : 0 < size x := (mul_pos hη hn).trans_le (hSize x).1
    have hb : 0 < b := mul_pos (mul_pos (hPos _) (hPos _)) (hγ.trans_le (hDensity _ _ hxy).1)
    rw [template_physical_incidence H F w hadj.ne,← sum_filter]
    refine reserve_face_scale_load_error faces types H.lab (fun z => w {u,v,z})
      (mass (H.lab u) (H.lab v)) size (density (H.lab u)) (density (H.lab v))
      hb hγ hζ ?_ (hTotal _ _ hxy) ?_ (fun z _ => hPos z) ?_ ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _,(reserve_allowed_data (mem_filter.mp hs).2).2.2.2⟩
    · intro z hz
      exact (mul_nonneg hθ.le (sq_nonneg n)).trans (hMass _ _ _ (mem_filter.mp hz).2).1
    · intro z hz
      obtain ⟨_,hxz,hyz⟩ := SupportsPair.of_triple (mem_filter.mp hz).2
      exact ⟨(hDensity _ _ hxz).1,(hDensity _ _ hyz).1⟩
    · intro z hz
      rw [hRead (mem_filter.mp hz).2]
      dsimp only [g,b]
      rw [div_div]
      congr 1
      ring
    · intro z hz
      have hsame : faces.filter (fun q => H.lab q = z) =
          (univ : Finset V).filter (fun q => IsAllowed H F {u,v,q} ∧ H.lab q = z) := by
        ext q
        simp only [faces,mem_filter,mem_univ,true_and]
      rw [hsame]
      exact hCount u v z hadj (mem_filter.mp hz).2

#print axioms reserve_starting_weights_of_typical

end

end DLP.PaperC
