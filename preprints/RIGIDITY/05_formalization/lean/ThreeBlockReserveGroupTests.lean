import ThreeBlockReserveTestCount
import ThreeBlockReserveUniformSample

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

/-- A single test family includes every degree, witness, and reserve
query by giving each queried root its requested label. -/
noncomputable def reserveGroupTests {V C L : Type*} [Fintype V] [Fintype C] [Fintype L]
    (cell : V → C) (k : ℕ) : Finset (C × Finset (V × L)) :=
  (univ ×ˢ (range (k+1)).biUnion (fun j => (univ : Finset (V × L)).powersetCard j)).filter
    (fun q =>
      (∀ p ∈ q.2, cell p.1 ≠ q.1) ∧
      ∀ a ∈ q.2, ∀ b ∈ q.2, a.1 = b.1 → a.2 = b.2)

noncomputable def reserveGroupRoots {V C L : Type*} (q : C × Finset (V × L)) : Finset V :=
  q.2.image Prod.fst

noncomputable def reserveGroupPool {V C L : Type*} [Fintype V]
    (cell : V → C) (live : V → V → Prop) (q : C × Finset (V × L)) : Finset V :=
  univ.filter (fun v => cell v = q.1 ∧ ∀ r ∈ reserveGroupRoots q, live r v)

/-- Distinct queried roots carry one label each, so arbitrary
requests of bounded order embed in the common test family. -/
theorem reserve_group_test_of_roots {V C L : Type*} [Fintype V] [Fintype C] [Fintype L]
    (cell : V → C) (k : ℕ) (z : C) (S : Finset V) (color : V → L)
    (hS : S.card ≤ k) (hSep : ∀ r ∈ S, cell r ≠ z) :
    let q := (z, S.image (fun r => (r,color r)))
    q ∈ reserveGroupTests cell k ∧ reserveGroupRoots q = S := by
  dsimp
  have hInj : Function.Injective (fun r => (r,color r)) :=
    fun _ _ h => congrArg Prod.fst h
  have hCard := card_image_of_injective S hInj
  constructor
  · unfold reserveGroupTests
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,?_⟩,?_,?_⟩
    · refine mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hS),?_⟩
      exact mem_powersetCard.mpr ⟨subset_univ _,hCard⟩
    · intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      exact hSep r hr
    · intro a ha b hb h
      obtain ⟨r,_,rfl⟩ := mem_image.mp ha
      obtain ⟨s,_,rfl⟩ := mem_image.mp hb
      exact congrArg color h
  · unfold reserveGroupRoots
    simp [image_image,Function.comp_def]

theorem reserve_group_test_bounds {V C L : Type*} [Fintype V] [Fintype C] [Fintype L]
    (cell : V → C) (live : V → V → Prop) (k n : ℕ)
    (hV : Fintype.card V ≤ n) (hn : 1 ≤ n) (hL : 1 ≤ Fintype.card L) :
    (reserveGroupTests (L := L) cell k).card ≤
        (Fintype.card C * (k+1) * Fintype.card L^k)*n^k ∧
    ∀ q ∈ reserveGroupTests (L := L) cell k,
      Disjoint (reserveGroupRoots q) (reserveGroupPool cell live q) ∧
        (reserveGroupPool cell live q).card ≤ n := by
  constructor
  · apply reserve_card_star_tests _ id k n (fun _ _ _ _ h => h) _ hV hn hL
    intro q hq
    obtain ⟨j,hj,hP⟩ := mem_biUnion.mp (mem_product.mp (mem_filter.mp hq).1).2
    have hCard := (mem_powersetCard.mp hP).2
    change q.2.card ≤ k
    rw [hCard]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  · intro q hq
    refine ⟨disjoint_left.mpr (fun r hR hP => ?_),?_⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hR
      exact (mem_filter.mp hq).2.1 p hp (mem_filter.mp hP).2.1
    · exact (card_le_card (subset_univ _)).trans (by simpa using hV)

/-- The concrete test family admits one preliminary assignment.
It is enough to keep the tests whose requested labels may be drawn. -/
theorem reserve_group_star_sample {C L : Type*} [Fintype C] [Fintype L]
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ Fintype.card L) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {V : Type*} [Fintype V],
      Fintype.card V ≤ n → ∀ (cell : V → C) (live : V → V → Prop)
      {A : Sym2 V → Type*} [∀ e, Fintype (A e)] (rate : ∀ e, A e → ℝ≥0),
      (∀ e, ∑ l, rate e l = 1) →
      ∀ (tests : Finset (C × Finset (V × L))), tests ⊆ reserveGroupTests cell k →
        ∀ target : (C × Finset (V × L)) → ∀ e, A e,
        ∃ sample : ∀ e, A e, ∀ q ∈ tests,
          |(reserveStarCount sample (target q) (reserveGroupRoots q) (reserveGroupPool cell live q) : ℝ) -
            ∑ v ∈ reserveGroupPool cell live q, ∏ r ∈ reserveGroupRoots q,
              (rate s(r,v) (target q s(r,v)) : ℝ)| < ε*n := by
  let B := Fintype.card C * (k+1) * Fintype.card L^k
  obtain ⟨N,hN⟩ := reserve_uniform_star_sample (C := (B : ℝ)) k hε
  refine ⟨N+1,?_⟩
  intro n hn V _ hV cell live A _ rate hNorm tests hTests target
  obtain ⟨hCard,hSep⟩ := reserve_group_test_bounds (L := L) cell live k n hV (by omega) hL
  have hCount : (tests.card : ℝ) ≤ (B : ℝ)*(n : ℝ)^k := by
    exact_mod_cast (card_le_card hTests).trans hCard
  exact hN n (by omega) rate hNorm tests reserveGroupRoots (reserveGroupPool cell live)
    target (fun _ => ε*n) hCount (fun q hq => ⟨(hSep q (hTests hq)).1,(hSep q (hTests hq)).2,le_rfl⟩)

noncomputable def reserveGroupColor {V C L : Type*}
    (fallback : L) (q : C × Finset (V × L)) (r : V) : L :=
  if h : ∃ l, (r,l) ∈ q.2 then h.choose else fallback

theorem reserve_group_query_color {V C L : Type*} [Fintype V] [Fintype C] [Fintype L]
    (cell : V → C) (k : ℕ) (fallback : L) (q : C × Finset (V × L))
    (hq : q ∈ reserveGroupTests cell k) {r : V} {l : L} (hl : (r,l) ∈ q.2) :
    reserveGroupColor fallback q r = l := by
  have he : ∃ l, (r,l) ∈ q.2 := ⟨l,hl⟩
  simp only [reserveGroupColor,dif_pos he]
  exact (mem_filter.mp hq).2.2 _ he.choose_spec _ hl rfl

/-- Encode a requested color in the dependent alphabet of its physical
edge. Separation of roots and pool makes the requested orientation
unique, including for edges shared by several possible stars. -/
theorem reserve_group_test_targets {V C L : Type*} [Fintype V] [Fintype C] [Fintype L]
    (cell : V → C) (live : V → V → Prop) (k : ℕ) (fallback : L)
    {A : Sym2 V → Type*} (initial : ∀ e, A e) (color : ∀ e, A e → L)
    (tests : Finset (C × Finset (V × L))) (hTests : tests ⊆ reserveGroupTests cell k)
    (hAllowed : ∀ q ∈ tests, ∀ r ∈ reserveGroupRoots q, ∀ v ∈ reserveGroupPool cell live q,
      ∃ a, color s(r,v) a = reserveGroupColor fallback q r) :
    ∃ target : (C × Finset (V × L)) → ∀ e, A e,
      ∀ q ∈ tests, ∀ r ∈ reserveGroupRoots q, ∀ v ∈ reserveGroupPool cell live q,
        color s(r,v) (target q s(r,v)) = reserveGroupColor fallback q r := by
  let wanted (q : C × Finset (V × L)) (e : Sym2 V) (a : A e) : Prop :=
    ∀ r ∈ reserveGroupRoots q, ∀ v ∈ reserveGroupPool cell live q,
      s(r,v) = e → color e a = reserveGroupColor fallback q r
  let target (q : C × Finset (V × L)) (e : Sym2 V) : A e :=
    if h : ∃ a, wanted q e a then h.choose else initial e
  refine ⟨target,?_⟩
  intro q hq r hr v hv
  obtain ⟨a,ha⟩ := hAllowed q hq r hr v hv
  have hWanted : ∃ a, wanted q s(r,v) a := by
    refine ⟨a,?_⟩
    intro r' hr' v' hv' he
    obtain h₁ | h₂ := Sym2.eq_iff.mp he
    · simpa only [h₁.1] using ha
    · obtain ⟨p,hp,hp'⟩ := mem_image.mp hr'
      have hSep := (mem_filter.mp (hTests hq)).2.1 p hp
      have hCell := (mem_filter.mp hv).2.1
      exact False.elim (hSep (by simpa only [hp',h₂.1] using hCell))
  simp only [target,dif_pos hWanted]
  exact hWanted.choose_spec r hr v hv rfl

#print axioms reserve_group_query_color
#print axioms reserve_group_test_targets

#print axioms reserve_group_star_sample

#print axioms reserve_group_test_of_roots
#print axioms reserve_group_test_bounds

end DLP.PaperC
