import ThreeBlockPlacementSufficiency
import ThreeBlockPlacementFromDegreeRecords
import ThreeBlockPlacementTinyDiagram

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C I : Type} [Fintype V] [Fintype C] [LinearOrder C] {cell : V → C}

set_option maxHeartbeats 1800000 in
/-- Unordered integer types and their degree equations give the
ordered list of physical records and the tiny pieces used in placement. -/
theorem placement_suffices_unordered_records (K q W H b b' L : ℕ)
    (hRealize : PlacementRecordsAt (C := C) K q W H b b' L)
    (G : Host V I) (F : Set (Multiset I)) (kept named : Finset C)
    (types : Finset (Finset C)) (p : Finset C → ℕ) (d : V → Finset C → ℕ)
    (diagram : Finset (Finset V))
    (hKept : kept.Nonempty) (hK : kept.card ≤ K) (hH : named.card ≤ H)
    (hApart : Disjoint kept named)
    (hSize : ∀ x ∈ kept, L ≤ Fintype.card (ReserveFibre cell x))
    (hOrder : ∀ x y, x ∈ kept → y ∈ kept → x < y →
      Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y))
    (hNamed : ∀ x ∈ named, ∃ u, cell u = x ∧ ∀ v, cell v = x → v = u)
    (hTypeCount : types.card ≤ q) (hTriples : ∀ j ∈ types, j.card = 3)
    (hAllowed : ∀ j ∈ types, ∀ T : Finset V, T.card = 3 → T.image cell = j → IsAllowed G F T)
    (hActive : ∀ j ∈ types, j ⊆ kept ∪ named)
    (hGap : ∀ j ∈ types, p j < b ∨ b' ≤ p j)
    (hWidth : ∀ j ∈ types, ∀ u, cell u ∈ j →
      |(d u j : ℝ)-p j/Fintype.card (ReserveFibre cell (cell u))| ≤ W)
    (hSupport : ∀ j ∈ types, ∀ u, cell u ∉ j → d u j = 0)
    (hCol : ∀ j ∈ types, ∀ c ∈ j, ∑ u ∈ univ.filter (fun u => cell u = c), d u j = p j)
    (hRows : ∀ u c, placementDirectedDegree cell (edges G) u c =
      ∑ j ∈ types, if c ∈ j ∧ cell u ≠ c then d u j else 0)
    (hDiagram : IsDecomposition G F (diagram.biUnion triEdges) diagram)
    (hTinyCount : ∀ j ∈ types, p j < b → (diagram.filter (fun T => T.image cell = j)).card = p j)
    (hTinyDegree : ∀ j ∈ types, p j < b → ∀ u,
      ((diagram.filter (fun T => T.image cell = j)).filter (fun T => u ∈ T)).card = d u j) :
    ∃ D : Finset (Finset V), IsDecomposition G F (edges G) D := by
  obtain ⟨demand,hD,hLen,hSort,hLoad⟩ :=
    placement_list_of_unordered_records types p d hTriples hSupport (by
      intro j hj c hc
      convert hCol j hj c hc using 1
      exact sum_congr (by ext u; simp only [mem_filter]) (fun _ _ => rfl))
  let order := reserveSortedLabels types.attach (fun j => p j.1)
  let part (j : ↥types) := diagram.filter (fun T => T.image cell = j.1)
  let little := order.filter (fun j => decide ((demand j).count < b))
  have hType (j : ↥types) : ({(demand j).x,(demand j).y,(demand j).z} : Finset C) = j.1 := by
    ext x
    rw [← (hD j).2.1]
    simp only [PlacementDemand.Contains,mem_insert,mem_singleton,eq_comm]
  have hPart (j : ↥types) (hj : j ∈ little) : (demand j).Realizes G F (part j) := by
    have hTiny : p j.1 < b := by
      rw [← (hD j).1]
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    exact placement_realizes_tiny_type G F (demand j) diagram hDiagram (part j) (filter_subset _ _)
      (fun T hT => by
        have he : T.image cell = j.1 := (mem_filter.mp hT).2
        have h := he.trans (hType j).symm
        ext x
        simpa only [mem_image,mem_insert,mem_singleton] using Iff.of_eq (congrArg (fun s : Finset C => x ∈ s) h))
      ((hTinyCount j.1 j.2 hTiny).trans (hD j).1.symm)
      (fun u => (hTinyDegree j.1 j.2 hTiny u).trans ((hD j).2.2 u).symm)
  have hTinyPieces : List.Forall₂ (fun P D => P.Realizes G F D) (little.map demand) (little.map part) := by
    have aux (js : List ↥types) (hs : ∀ j ∈ js, j ∈ little) :
        List.Forall₂ (fun P D => P.Realizes G F D) (js.map demand) (js.map part) := by
      induction js with
      | nil => exact List.Forall₂.nil
      | cons j tail ih =>
        exact List.Forall₂.cons (hPart j (hs j List.mem_cons_self))
          (ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)))
    exact aux little (fun _ h => h)
  have hLittleNoDup : little.Nodup :=
    (((List.mergeSort_perm types.attach.toList _).nodup_iff).mpr (nodup_toList _)).sublist List.filter_sublist
  have hPiecesApart : (little.map part).Pairwise (fun P Q => Disjoint (P.biUnion triEdges) (Q.biUnion triEdges)) := by
    rw [List.pairwise_map]
    exact hLittleNoDup.imp (fun {j k} hne => by
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨P,hP,hPE⟩ := mem_biUnion.mp he
      obtain ⟨Q,hQ,hQE⟩ := mem_biUnion.mp hf
      have hP' : P.image cell = j.1 := (mem_filter.mp hP).2
      have hQ' : Q.image cell = k.1 := (mem_filter.mp hQ).2
      have hPQ : P ≠ Q := by
        rintro rfl
        exact hne (Subtype.ext (hP'.symm.trans hQ'))
      exact disjoint_left.mp (hDiagram.2.1 (mem_filter.mp hP).1 (mem_filter.mp hQ).1 hPQ) hPE hQE)
  have hFilter : (order.map demand).filter (fun P => decide (P.count < b)) = little.map demand := by
    rw [List.filter_map]
    rfl
  have hMember (P : PlacementDemand cell) (hp : P ∈ order.map demand) : ∃ j : ↥types, demand j = P := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨j,rfl⟩
  unfold PlacementRecordsAt at hRealize
  obtain ⟨D,hDComp,_⟩ :=
    hRealize G F kept named (order.map demand) (little.map part) hKept hK hH hApart hSize hOrder hNamed
      hSort (hLen.trans_le hTypeCount)
      (fun P hp => by
        obtain ⟨j,rfl⟩ := hMember P hp
        intro u v w hu hv hw
        have huv : u ≠ v := fun h => (demand j).xy (hu.symm.trans ((congrArg cell h).trans hv))
        have huw : u ≠ w := fun h => (demand j).xz (hu.symm.trans ((congrArg cell h).trans hw))
        have hvw : v ≠ w := fun h => (demand j).yz (hv.symm.trans ((congrArg cell h).trans hw))
        exact hAllowed j.1 j.2 {u,v,w} (card_eq_three.mpr ⟨u,v,w,huv,huw,hvw,rfl⟩)
          (by simpa only [image_insert,image_singleton,hu,hv,hw] using hType j))
      (fun P hp x hx => by
        obtain ⟨j,rfl⟩ := hMember P hp
        exact mem_union.mp (hActive j.1 j.2 ((hD j).2.1 x |>.mp hx)))
      (fun P hp => by
        obtain ⟨j,rfl⟩ := hMember P hp
        simpa only [(hD j).1] using hGap j.1 j.2)
      (hFilter.symm ▸ hTinyPieces) hPiecesApart
      (fun P hp u hu => by
        obtain ⟨j,rfl⟩ := hMember P hp
        simpa only [(hD j).1,(hD j).2.2] using hWidth j.1 j.2 u ((hD j).2.1 _ |>.mp hu))
      (fun u c => by
        rw [hRows]
        convert (hLoad u c).symm using 1
        apply sum_congr rfl
        intro j _
        by_cases h : c ∈ j ∧ cell u ≠ c <;> simp [h])
  exact ⟨D,hDComp⟩

#print axioms placement_suffices_unordered_records

end

end DLP.PaperC
