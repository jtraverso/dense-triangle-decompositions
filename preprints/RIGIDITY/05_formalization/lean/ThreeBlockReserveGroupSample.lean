import ThreeBlockReserveGroupLedger
import ThreeBlockReserveGroupTests

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

variable {V C L : Type*} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}

def reserveCellVertices (cell : V → C) (z : C) : Finset V :=
  univ.filter (fun v => cell v = z)

def reserveQueryMatches (cell : V → C) (A : V → V → Option L)
    (z : C) (S : Finset V) (kind : V → L) : Finset V :=
  (reserveCellVertices cell z).filter (fun v => ∀ r ∈ S, A r v = some (kind r))

namespace ReserveGroupLedger

variable (G : ReserveGroupLedger cell pairs L)

def raw (fallback : L) (sample : ∀ e, G.edgeLabels fallback e) (u v : V) : Option L :=
  if G.live u v then some (sample s(u,v)).1 else none

def rateOn (fallback : L) (e : Sym2 V) (l : L) : ℝ≥0 :=
  if h : l ∈ G.edgeLabels fallback e then G.edgeRate fallback e ⟨l,h⟩ else 0

theorem rateOn_pair (fallback : L) (p : pairs) {e : Sym2 V}
    (he : pairOf cell e = p.1) (l : (G.pair p).labels) :
    G.rateOn fallback e l.1 = (G.pair p).rate l := by
  have hl : l.1 ∈ G.edgeLabels fallback e := by
    rw [G.edgeLabels_pair fallback p he]
    exact l.2
  simp only [rateOn,dif_pos hl]
  exact G.edgeRate_pair fallback p he _

def liveCandidates (z : C) (S : Finset V) : Finset V :=
  (reserveCellVertices cell z).filter (fun v => ∀ r ∈ S, G.live r v)

def AdmitsQuery (fallback : L) (z : C) (S : Finset V) (kind : V → L) : Prop :=
  ∀ r ∈ S, ∀ v ∈ G.liveCandidates z S, kind r ∈ G.edgeLabels fallback s(r,v)

def Windows (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (k n : ℕ) (ε : ℝ) : Prop :=
  ∀ z (S : Finset V) (kind : V → L), S.card ≤ k →
    (∀ r ∈ S, cell r ≠ z) → G.AdmitsQuery fallback z S kind →
    |((reserveQueryMatches cell (G.raw fallback sample) z S kind).card : ℝ) -
      ∑ v ∈ G.liveCandidates z S, ∏ r ∈ S, (G.rateOn fallback s(r,v) (kind r) : ℝ)| ≤ ε*n

/-- Simultaneous windows for physical queries, with labels read in
the actual alphabet on each edge. The input determines which labels
and edges are available, and the output is a single sample. -/
theorem sample_windows [Fintype L] (fallback : L) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {W : Type*} [Fintype W]
    {cell' : W → C} {pairs' : Finset (C × C)} (G' : ReserveGroupLedger cell' pairs' L),
    Fintype.card W ≤ n →
    (∀ p : pairs', ∑ l, (G'.pair p).rate l = 1) →
    ∃ sample : ∀ e, G'.edgeLabels fallback e, G'.Windows fallback sample k n ε := by
  have hL : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨fallback⟩
  obtain ⟨N,hN⟩ := reserve_group_star_sample (C := C) (L := L) k hε hL
  refine ⟨N,?_⟩
  intro n hn W _ cell' pairs' G' hW hRate
  let tests := (reserveGroupTests (L := L) cell' k).filter
    (fun q => G'.AdmitsQuery fallback q.1 (reserveGroupRoots q) (reserveGroupColor fallback q))
  have hSubset : tests ⊆ reserveGroupTests cell' k := filter_subset _ _
  have hAllow (q : C × Finset (W × L)) (hq : q ∈ tests) (r : W) (hr : r ∈ reserveGroupRoots q)
      (v : W) (hv : v ∈ reserveGroupPool cell' G'.live q) :
      ∃ a : G'.edgeLabels fallback s(r,v), a.1 = reserveGroupColor fallback q r := by
    have hAdm := (mem_filter.mp hq).2
    have hv' : v ∈ G'.liveCandidates q.1 (reserveGroupRoots q) := by
      simpa [reserveGroupPool,liveCandidates,reserveCellVertices,mem_filter,and_assoc] using hv
    exact ⟨⟨_,hAdm r hr v hv'⟩,rfl⟩
  obtain ⟨target,hTarget⟩ := reserve_group_test_targets cell' G'.live k fallback
    (G'.initial fallback) (fun _ a => a.1) tests hSubset hAllow
  obtain ⟨sample,hSample⟩ := hN n hn hW cell' G'.live (G'.edgeRate fallback)
    (G'.edgeRate_norm fallback hRate) tests hSubset target
  refine ⟨sample,?_⟩
  intro z S kind hS hSep hBy
  let q := (z,S.image (fun r => (r,kind r)))
  obtain ⟨hq,hRoots⟩ := reserve_group_test_of_roots cell' k z S kind hS hSep
  have hc (r : W) (hr : r ∈ S) : reserveGroupColor fallback q r = kind r :=
    reserve_group_query_color cell' k fallback q hq (mem_image_of_mem _ hr)
  have hq' : q ∈ tests := by
    apply mem_filter.mpr
    refine ⟨hq,?_⟩
    rw [hRoots]
    intro r hr v hv
    rw [hc r hr]
    exact hBy r hr v hv
  have hPool : reserveGroupPool cell' G'.live q = G'.liveCandidates z S := by
    ext v
    simp [reserveGroupPool,liveCandidates,reserveCellVertices,hRoots,q,mem_filter,and_assoc]
  have hChosen (r : W) (hr : r ∈ S) (v : W) (hv : v ∈ G'.liveCandidates z S) :
      (target q s(r,v)).1 = kind r := by
    rw [← hc r hr]
    apply hTarget q hq' r (by rwa [hRoots]) v
    rwa [hPool]
  have hMatches :
      reserveStarCount sample (target q) (reserveGroupRoots q) (reserveGroupPool cell' G'.live q) =
        (reserveQueryMatches cell' (G'.raw fallback sample) z S kind).card := by
    rw [hRoots,hPool]
    unfold reserveStarCount
    congr 1
    ext v
    simp only [mem_filter,liveCandidates,reserveQueryMatches]
    constructor
    · rintro ⟨⟨hv,hLive⟩,hEq⟩
      refine ⟨hv,fun r hr => ?_⟩
      have hi : v ∈ G'.liveCandidates z S := mem_filter.mpr ⟨hv,hLive⟩
      unfold raw
      rw [if_pos (hLive r hr),hEq r hr,hChosen r hr v hi]
    · rintro ⟨hv,hEq⟩
      have hLive (r : W) (hr : r ∈ S) : G'.live r v := by
        by_contra h
        simpa [raw,h] using hEq r hr
      have hi : v ∈ G'.liveCandidates z S := mem_filter.mpr ⟨hv,hLive⟩
      refine ⟨⟨hv,hLive⟩,fun r hr => Subtype.ext ?_⟩
      rw [hChosen r hr v hi]
      simpa [raw,hLive r hr] using hEq r hr
  have hMean :
      (∑ v ∈ reserveGroupPool cell' G'.live q, ∏ r ∈ reserveGroupRoots q,
        (G'.edgeRate fallback s(r,v) (target q s(r,v)) : ℝ)) =
      ∑ v ∈ G'.liveCandidates z S, ∏ r ∈ S, (G'.rateOn fallback s(r,v) (kind r) : ℝ) := by
    rw [hPool,hRoots]
    apply sum_congr rfl
    intro v hv
    apply prod_congr rfl
    intro r hr
    unfold rateOn
    rw [dif_pos (hBy r hr v hv)]
    congr 2
    exact Subtype.ext (hChosen r hr v hv)
  exact (hMatches ▸ (hMean ▸ hSample q hq')).le

end ReserveGroupLedger

#print axioms ReserveGroupLedger.sample_windows

end

end DLP.PaperC
