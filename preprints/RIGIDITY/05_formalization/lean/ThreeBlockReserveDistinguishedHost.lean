import ThreeBlockReserveGroupRepair
import ThreeBlockReserveGeometry

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

/-- The reserved graph uses the distinguished label of each pair of
cells. Pairs with no distinguished label contribute no edges. -/
def ReserveGroupLedger.reservedHost {V C L : Type}
    [Fintype V] [Fintype C] [LinearOrder C] {cell : V → C} {pairs : Finset (C × C)}
    (G : ReserveGroupLedger cell pairs L) (A : G.Assignments)
    (pick : Sym2 C → Option L) : Host V C where
  lab := cell
  G := {
    Adj := fun u v => ∃ l, pick s(cell u,cell v) = some l ∧ G.assembled A u v = some l
    symm := by
      refine ⟨?_⟩
      intro u v h
      obtain ⟨l,hl,he⟩ := h
      exact ⟨l,by rwa [Sym2.eq_swap],by rwa [G.assembled_symm A v u]⟩
    loopless := by
      refine ⟨?_⟩
      intro u h
      obtain ⟨l,_,hl⟩ := h
      have he : (cell u,cell u) ∉ pairs := fun h => (lt_irrefl _) (G.ordered _ h)
      simp [ReserveGroupLedger.assembled,he] at hl
  }

namespace ReserveGroupLedger

variable {V C L : Type} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}
variable (G : ReserveGroupLedger cell pairs L)

theorem reserved_adj (A : G.Assignments)
    (pick : Sym2 C → Option L) {u v : V} {l : L}
    (hl : pick s(cell u,cell v) = some l) :
    (G.reservedHost A pick).G.Adj u v ↔ G.assembled A u v = some l := by
  change (∃ a, pick s(cell u,cell v) = some a ∧ G.assembled A u v = some a) ↔ _
  simp [hl]

theorem reserved_pair_count (A : G.Assignments)
    (pick : Sym2 C → Option L) (p : pairs) (l : (G.pair p).labels)
    (hl : pick s(p.1.1,p.1.2) = some l.1)
    (hLeft : ∀ r, reserveRowCount (A p) r l = (G.pair p).left r l)
    (hRight : ∀ c, reserveColumnCount (A p) c l = (G.pair p).right c l) :
    (∀ r : ReserveFibre cell p.1.1,
      ((univ : Finset (ReserveFibre cell p.1.2)).filter
        (fun c => (G.reservedHost A pick).G.Adj r.1 c.1)).card = (G.pair p).left r l) ∧
    (∀ c : ReserveFibre cell p.1.2,
      ((univ : Finset (ReserveFibre cell p.1.1)).filter
        (fun r => (G.reservedHost A pick).G.Adj r.1 c.1)).card = (G.pair p).right c l) := by
  have he (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
      (G.reservedHost A pick).G.Adj r.1 c.1 ↔ A p r c = some l := by
    rw [G.reserved_adj A pick (by rw [r.2,c.2]; exact hl),G.assembled_fibre A p r c]
    cases ha : A p r c with
    | none => simp
    | some a =>
      simp only [Option.map_some,Option.some.injEq]
      exact Subtype.ext_iff.symm
  have cardEq {W : Type} [Fintype W] (B : W → Option (G.pair p).labels) :
      ((univ.filter (fun w => B w = some l)).card : ℤ) =
        reserveRowCount (fun (_ : Unit) w => B w) () l := by
    unfold reserveRowCount reserveLabelScore
    rw [card_filter]
    push_cast
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  constructor
  · intro r
    have hF : (univ.filter (fun c => (G.reservedHost A pick).G.Adj r.1 c.1)) =
        univ.filter (fun c => A p r c = some l) := by
      ext c
      simp only [mem_filter,mem_univ,true_and,he]
    rw [hF]
    exact_mod_cast (cardEq (A p r)).trans (hLeft r)
  · intro c
    have hF : (univ.filter (fun r => (G.reservedHost A pick).G.Adj r.1 c.1)) =
        univ.filter (fun r => A p r c = some l) := by
      ext r
      simp only [mem_filter,mem_univ,true_and,he]
    rw [hF]
    exact_mod_cast (cardEq (fun r => A p r c)).trans (hRight c)

end ReserveGroupLedger

#print axioms ReserveGroupLedger.reserved_pair_count

end

end DLP.PaperC
