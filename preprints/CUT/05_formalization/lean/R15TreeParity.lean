module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Finset.Filter

@[expose] public section

namespace DLP.Round15
open Finset Classical

variable {V : Type*}

/-- Each non-root vertex labels a distinct unordered parent edge. -/
theorem depth_two_parent_edge_injective (root : V) (p : V → V)
    (hdepth : ∀ v ≠ root, p (p v) = root) :
    Function.Injective (fun v : {v : V // v ≠ root} => s(v.val, p v.val)) := by
  intro u v huv
  rcases Sym2.eq_iff.mp huv with h | h
  · exact Subtype.val_injective h.1
  · have hcycle : p (p u.val) = u.val := (congrArg p h.2).trans h.1.symm
    exact False.elim (u.property (hcycle.symm.trans (hdepth u.val u.property)))

/-- A nonempty selection of parent edges has an odd-degree vertex.
The selected child vertices index the edges, with the root excluded. -/
theorem depth_two_even_selection_empty (root : V) (p : V → V)
    (hdepth : ∀ v ≠ root, p (p v) = root)
    (S : Finset V) (hroot : root ∉ S)
    (hdeg : ∀ v, Even ((if v ∈ S then 1 else 0) +
      ((S.filter fun w => p w = v).card))) : S = ∅ := by
  have hfar (v : V) (hv : v ∈ S) : p v = root := by
    by_contra hn
    have hempty : (S.filter fun w => p w = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwS, hwv⟩ := mem_filter.mp hw
      have hwr : w ≠ root := fun he => hroot (he ▸ hwS)
      exact hn (hwv ▸ hdepth w hwr)
    exact (by simpa [hv, hempty] using hdeg v : False)
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hvr : v ≠ root := fun he => hroot (he ▸ hv)
  have hempty : (S.filter fun w => p w = v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwS, hwv⟩ := mem_filter.mp hw
    exact hvr (hwv.symm.trans (hfar w hwS))
  exact (by simpa [hv, hempty] using hdeg v : False)

/-- Even incidence on a set of actual unordered parent edges forces the set
of selected children to be empty. -/
theorem depth_two_even_edges_empty (root : V) (p : V → V)
    (hdepth : ∀ v ≠ root, p (p v) = root)
    (S : Finset {v : V // v ≠ root})
    (hdeg : ∀ v, Even (((S.map ⟨fun w => s(w.val, p w.val),
      depth_two_parent_edge_injective root p hdepth⟩).filter (v ∈ ·)).card)) :
    S = ∅ := by
  let val : {v : V // v ≠ root} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let edge : {v : V // v ≠ root} ↪ Sym2 V :=
    ⟨fun w => s(w.val, p w.val), depth_two_parent_edge_injective root p hdepth⟩
  let U := S.map val
  have hroot : root ∉ U := by
    intro h
    obtain ⟨w, _, hw⟩ := mem_map.mp h
    exact w.property hw
  have hU : U = ∅ := by
    apply depth_two_even_selection_empty root p hdepth U hroot
    intro v
    have hcount : ((S.map edge).filter (v ∈ ·)).card =
        (U.filter fun w => w = v ∨ p w = v).card := by
      simp only [U, filter_map, card_map, Function.comp_apply, edge,
        val, Function.Embedding.coeFn_mk, Sym2.mem_iff, eq_comm]
    have hd : Disjoint (U.filter fun w => w = v) (U.filter fun w => p w = v) := by
      apply disjoint_left.mpr
      intro w hw hw'
      obtain ⟨hwU, hwv⟩ := mem_filter.mp hw
      have hfixed : p w = w := (mem_filter.mp hw').2.trans hwv.symm
      have hne : w ≠ root := fun he => hroot (he ▸ hwU)
      apply hne
      simpa only [hfixed] using hdepth w hne
    have hsingle : (U.filter fun w => w = v) = if v ∈ U then {v} else ∅ := by
      ext w
      by_cases hv : v ∈ U
      · simp only [hv, if_true, mem_singleton, mem_filter]
        exact ⟨And.right, fun he => ⟨he.symm ▸ hv,he⟩⟩
      · simp only [hv, if_false, notMem_empty, mem_filter, iff_false]
        rintro ⟨hw, rfl⟩
        exact hv hw
    have he := hdeg v
    change Even (((S.map edge).filter (v ∈ ·)).card) at he
    rw [hcount, filter_or, card_union_of_disjoint hd, hsingle] at he
    by_cases hv : v ∈ U <;> simpa [hv] using he
  exact map_eq_empty.mp hU

end DLP.Round15

#print axioms DLP.Round15.depth_two_even_selection_empty
#print axioms DLP.Round15.depth_two_parent_edge_injective
#print axioms DLP.Round15.depth_two_even_edges_empty
