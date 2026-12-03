import ThreeBlockPlacementPhysical
import ThreeBlockPlacementColumn

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable def placementCellPairs {V C : Type*} [Fintype V]
    (cell : V → C) (used : Finset (Sym2 V)) (x y : C) : Finset (V × V) :=
  (placementPhysicalPairs used).filter (fun p => cell p.1 = x ∧ cell p.2 = y)

/-- Realize one prescribed type in the physical host. The three
marginals have a common total. All fresh pairs are checked against the
already used physical edges. -/
theorem placement_realize_type_typed {V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C) (x y z : C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hAllowed : ∀ u v w, cell u = x → cell v = y → cell w = z → IsAllowed H F {u,v,w})
    (used : Finset (Sym2 V)) (p : ℕ) (da db dc : V → ℕ)
    (hSumA : ∑ v : V, da v = p) (hSumB : ∑ v : V, db v = p) (hSumC : ∑ v : V, dc v = p)
    (hx : ∀ v, 0 < da v → cell v = x) (hy : ∀ v, 0 < db v → cell v = y)
    (hz : ∀ v, 0 < dc v → cell v = z)
    (A B C₀ ΔAB ΔBA ΔAC ΔCA ΔBC ΔCB : ℕ)
    (hA : ∀ v, da v ≤ A) (hB : ∀ v, db v ≤ B) (hC : ∀ v, dc v ≤ C₀)
    (hABused : ∀ v, (placementPartners (placementCellPairs cell used x y) Prod.fst Prod.snd v).card ≤ ΔBA)
    (hBAused : ∀ v, (placementPartners (placementCellPairs cell used x y) Prod.snd Prod.fst v).card ≤ ΔAB)
    (hACused : ∀ v, (placementPartners (placementCellPairs cell used x z) Prod.fst Prod.snd v).card ≤ ΔCA)
    (hCAused : ∀ v, (placementPartners (placementCellPairs cell used x z) Prod.snd Prod.fst v).card ≤ ΔAC)
    (hBCused : ∀ v, (placementPartners (placementCellPairs cell used y z) Prod.fst Prod.snd v).card ≤ ΔCB)
    (hCBused : ∀ v, (placementPartners (placementCellPairs cell used y z) Prod.snd Prod.fst v).card ≤ ΔBC)
    (hSizeA : A + A*(ΔBA+B) + B*(ΔAB+A) + A*(ΔCA+C₀) + C₀*(ΔAC+A) < p)
    (hSizeB : B + B*(ΔAB+A) + A*(ΔBA+B) + B*(ΔCB+C₀) + C₀*(ΔBC+B) < p) :
    ∃ D : Finset (Finset V), IsDecomposition H F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧ D.card = p ∧
      (∀ v, cell v = x → (D.filter (fun T => v ∈ T)).card = da v) ∧
      (∀ v, cell v = y → (D.filter (fun T => v ∈ T)).card = db v) ∧
      (∀ v, cell v = z → (D.filter (fun T => v ∈ T)).card = dc v) ∧
      (∀ T ∈ D, ∃ u v w, T = {u,v,w} ∧ cell u = x ∧ cell v = y ∧ cell w = z) := by
  let rows : Finset (Fin p) := univ
  obtain ⟨a₀,ha₀⟩ := placement_column_of_degrees da p hSumA
  obtain ⟨b₀,hb₀⟩ := placement_column_of_degrees db p hSumB
  obtain ⟨c₀,hc₀⟩ := placement_column_of_degrees dc p hSumC
  let AB := placementCellPairs cell used x y
  let AC := placementCellPairs cell used x z
  let BC := placementCellPairs cell used y z
  have hP : rows.card = p := by simp [rows]
  obtain ⟨a,b,c,ha,hb,hc,hAB,hAC,hBC⟩ := placement_complete_three_columns
    rows a₀ b₀ c₀ AB AC BC A B C₀ ΔAB ΔBA ΔAC ΔCA ΔBC ΔCB
    (fun v => (ha₀ v).trans_le (hA v)) (fun v => (hb₀ v).trans_le (hB v))
    (fun v => (hc₀ v).trans_le (hC v)) hABused hBAused hACused hCAused hBCused hCBused
    (by rwa [hP]) (by rwa [hP])
  have hDa (v : V) : (rows.filter (fun r => a r = v)).card = da v := (ha v).trans (ha₀ v)
  have hDb (v : V) : (rows.filter (fun r => b r = v)).card = db v := (hb v).trans (hb₀ v)
  have hDc (v : V) : (rows.filter (fun r => c r = v)).card = dc v := (hc v).trans (hc₀ v)
  have hClr (column : Fin p → V) (d : V → ℕ) (t : C)
      (hD : ∀ v, (rows.filter (fun r => column r = v)).card = d v)
      (hSupp : ∀ v, 0 < d v → cell v = t) (r : Fin p) (hr : r ∈ rows) : cell (column r) = t := by
    apply hSupp
    rw [← hD]
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have hExtend (f g : Fin p → V) (q t : C)
      (hf : ∀ r ∈ rows, cell (f r) = q) (hg : ∀ r ∈ rows, cell (g r) = t)
      (h : PlacementPairClean rows (fun r => (f r,g r)) (placementCellPairs cell used q t)) :
      PlacementPairClean rows (fun r => (f r,g r)) (placementPhysicalPairs used) := by
    intro r hr
    exact ⟨fun he => (h r hr).1 (mem_filter.mpr ⟨he,hf r hr,hg r hr⟩),(h r hr).2⟩
  obtain ⟨D,hD,hAvoid,hCard,hdA,hdB,hdC,hShape⟩ := placement_physical_rows_typed H F cell rows a b c x y z
    hxy hxz hyz (hClr a da x hDa hx) (hClr b db y hDb hy) (hClr c dc z hDc hz)
    (fun r hr => hAllowed _ _ _ (hClr a da x hDa hx r hr) (hClr b db y hDb hy r hr)
      (hClr c dc z hDc hz r hr)) used
    (hExtend a b x y (hClr a da x hDa hx) (hClr b db y hDb hy) hAB)
    (hExtend a c x z (hClr a da x hDa hx) (hClr c dc z hDc hz) hAC)
    (hExtend b c y z (hClr b db y hDb hy) (hClr c dc z hDc hz) hBC)
  exact ⟨D,hD,hAvoid,hCard.trans hP,fun v hv => (hdA v hv).trans (hDa v),
    fun v hv => (hdB v hv).trans (hDb v),fun v hv => (hdC v hv).trans (hDc v),hShape⟩

theorem placement_realize_type {V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C) (x y z : C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hAllowed : ∀ u v w, cell u = x → cell v = y → cell w = z → IsAllowed H F {u,v,w})
    (used : Finset (Sym2 V)) (p : ℕ) (da db dc : V → ℕ)
    (hSumA : ∑ v : V, da v = p) (hSumB : ∑ v : V, db v = p) (hSumC : ∑ v : V, dc v = p)
    (hx : ∀ v, 0 < da v → cell v = x) (hy : ∀ v, 0 < db v → cell v = y)
    (hz : ∀ v, 0 < dc v → cell v = z)
    (A B C₀ ΔAB ΔBA ΔAC ΔCA ΔBC ΔCB : ℕ)
    (hA : ∀ v, da v ≤ A) (hB : ∀ v, db v ≤ B) (hC : ∀ v, dc v ≤ C₀)
    (hABused : ∀ v, (placementPartners (placementCellPairs cell used x y) Prod.fst Prod.snd v).card ≤ ΔBA)
    (hBAused : ∀ v, (placementPartners (placementCellPairs cell used x y) Prod.snd Prod.fst v).card ≤ ΔAB)
    (hACused : ∀ v, (placementPartners (placementCellPairs cell used x z) Prod.fst Prod.snd v).card ≤ ΔCA)
    (hCAused : ∀ v, (placementPartners (placementCellPairs cell used x z) Prod.snd Prod.fst v).card ≤ ΔAC)
    (hBCused : ∀ v, (placementPartners (placementCellPairs cell used y z) Prod.fst Prod.snd v).card ≤ ΔCB)
    (hCBused : ∀ v, (placementPartners (placementCellPairs cell used y z) Prod.snd Prod.fst v).card ≤ ΔBC)
    (hSizeA : A + A*(ΔBA+B) + B*(ΔAB+A) + A*(ΔCA+C₀) + C₀*(ΔAC+A) < p)
    (hSizeB : B + B*(ΔAB+A) + A*(ΔBA+B) + B*(ΔCB+C₀) + C₀*(ΔBC+B) < p) :
    ∃ D : Finset (Finset V), IsDecomposition H F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧ D.card = p ∧
      (∀ v, cell v = x → (D.filter (fun T => v ∈ T)).card = da v) ∧
      (∀ v, cell v = y → (D.filter (fun T => v ∈ T)).card = db v) ∧
      (∀ v, cell v = z → (D.filter (fun T => v ∈ T)).card = dc v) := by
  obtain ⟨D,hD,hAvoid,hCard,hdA,hdB,hdC,_⟩ := placement_realize_type_typed H F cell
    x y z hxy hxz hyz hAllowed used p da db dc hSumA hSumB hSumC hx hy hz
    A B C₀ ΔAB ΔBA ΔAC ΔCA ΔBC ΔCB hA hB hC hABused hBAused hACused hCAused hBCused hCBused
    hSizeA hSizeB
  exact ⟨D,hD,hAvoid,hCard,hdA,hdB,hdC⟩

#print axioms placement_realize_type_typed
#print axioms placement_realize_type

end DLP.PaperC
