import LeeEqualityAssembly
import RequestProject.TypedTriangle.ApplicationsOctahedronTransport

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

/-- The type restriction for a Lee model, expressed on a multiset of colors. -/
def leeModelTypes : Set (Multiset (Fin 4)) := {s | (s.map color).sum ≠ 0}

namespace LeeBlockLabels

variable {V : Type} [Fintype V] {t r : ℕ} (L : LeeBlockLabels V t)

def typedHost : Host V (Fin 4) := ⟨L.graph,L.colour⟩

theorem typed_edges_eq : edges L.typedHost = L.graph.edgeFinset := by
  ext e
  exact ⟨fun h => mem_edgeFinset.mpr (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp h⟩⟩

theorem allowed_triple {u v w : V} (huv : L.graph.Adj u v) (huw : L.graph.Adj u w)
    (hvw : L.graph.Adj v w)
    (hs : color (L.colour u) + color (L.colour v) + color (L.colour w) ≠ 0) :
    IsAllowed L.typedHost leeModelTypes {u,v,w} := by
  have hc := is3Clique_triple_iff.mpr ⟨huv,huw,hvw⟩
  refine ⟨hc.card_eq,hc.isClique,?_⟩
  change ((({u,v,w} : Finset V).val.map L.colour).map color).sum ≠ 0
  rw [Multiset.map_map]
  change (∑ x ∈ ({u,v,w} : Finset V), color (L.colour x)) ≠ 0
  simpa [sum_insert,huv.ne,huw.ne,hvw.ne,add_assoc] using hs

theorem allowed_triple_data {u v w : V} (h : IsAllowed L.typedHost leeModelTypes {u,v,w}) :
    L.graph.Adj u v ∧ L.graph.Adj u w ∧ L.graph.Adj v w ∧
    color (L.colour u) + color (L.colour v) + color (L.colour w) ≠ 0 := by
  obtain ⟨huv,huw,hvw⟩ := is3Clique_triple_iff.mp
    (show L.graph.IsNClique 3 {u,v,w} from ⟨h.2.1,h.1⟩)
  refine ⟨huv,huw,hvw,?_⟩
  have hh := h.2.2
  change ((({u,v,w} : Finset V).val.map L.colour).map color).sum ≠ 0 at hh
  rw [Multiset.map_map] at hh
  change (∑ x ∈ ({u,v,w} : Finset V), color (L.colour x)) ≠ 0 at hh
  simpa [sum_insert,huv.ne,huw.ne,hvw.ne,add_assoc] using hh

theorem allowed_iff_mem_model (T : Finset V) :
    IsAllowed L.typedHost leeModelTypes T ↔ T ∈ L.complex.faces := by
  rw [L.mem_complex_faces]
  have he : T.val.map L.colour ∈ leeModelTypes ↔ (∑ u ∈ T, color (L.colour u)) ≠ 0 := by
    change ((T.val.map L.colour).map color).sum ≠ 0 ↔ _
    rw [Multiset.map_map]
    rfl
  change (T.card = 3 ∧ L.graph.IsClique T ∧ T.val.map L.colour ∈ leeModelTypes) ↔ _
  rw [he]
  exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩

def colourCandidates (i : Fin 4) (roots avoid : Finset V) : Finset V :=
  univ.filter fun v => L.colour v = i ∧ (∀ u ∈ roots, L.graph.Adj u v) ∧ v ∉ avoid

theorem mem_colourCandidates {i : Fin 4} {roots avoid : Finset V} {v : V} :
    v ∈ L.colourCandidates i roots avoid ↔
      L.colour v = i ∧ (∀ u ∈ roots, L.graph.Adj u v) ∧ v ∉ avoid := by
  simp [colourCandidates]

/-- Each required adjacency removes at most one block in the target color. -/
theorem colourCandidates_card_ge (h : L.Balanced r) (i : Fin 4) (roots avoid : Finset V) :
    t*r - roots.card*r - avoid.card ≤ (L.colourCandidates i roots avoid).card := by
  let A := univ.filter fun v => L.colour v = i
  let bad (u : V) := univ.filter fun v => L.colour v = i ∧ ¬L.graph.Adj u v
  let B := roots.biUnion bad
  have hB : B.card ≤ roots.card*r :=
    card_biUnion_le_card_mul _ _ _ (fun u _ => (L.closed_missing_colour_card h u i).le)
  have he : L.colourCandidates i roots avoid = A \ (B ∪ avoid) := by
    ext v
    rw [L.mem_colourCandidates]
    simp only [A,B,bad,mem_sdiff,mem_filter,mem_univ,true_and,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hi,ha,havoid⟩
      exact ⟨hi,fun hn => hn.elim (fun ⟨u,hu,_,hbad⟩ => hbad (ha u hu)) havoid⟩
    · rintro ⟨hi,hn⟩
      exact ⟨hi,fun u hu => by_contra (fun hbad => hn (Or.inl ⟨u,hu,hi,hbad⟩)),
        hn ∘ Or.inr⟩
  have hA := L.colour_card h i
  have hh := card_le_card_sdiff_add_card (s := A) (t := B ∪ avoid)
  have huni := card_union_le B avoid
  change A.card = _ at hA
  rw [he]
  omega

/-- The Lee equality model satisfies the typed common-neighbor hypothesis
with the same parameter used for its order-six hinges. -/
theorem commonNbrCond_of_balanced (h : L.Balanced r) (ht : 5 ≤ t) :
    CommonNbrCond L.typedHost leeModelTypes (1/(64*(t : ℝ)^2)) := by
  intro u v huv i _
  have he : commonNbrs L.typedHost i u v = L.colourCandidates i {u,v} ∅ := by
    ext w
    rw [L.mem_colourCandidates]
    simp [commonNbrs,typedHost,and_assoc,and_left_comm,and_comm]
  have hc := L.colourCandidates_card_ge h i {u,v} ∅
  rw [card_pair huv,card_empty,Nat.sub_zero,← he] at hc
  have htR : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have htwo : 2*r ≤ t*r := Nat.mul_le_mul_right _ (by omega)
  have hpay : (1/(64*(t : ℝ)^2))*(4*((t : ℝ)*r)) = (r : ℝ)/(16*t) := by
    field_simp
    <;> ring
  have hsmall : (r : ℝ)/(16*t) ≤ (t : ℝ)*r-2*r := by
    have h1 : (r : ℝ)/(16*t) ≤ r := by
      apply (div_le_iff₀ (by positivity : 0 < 16*(t : ℝ))).mpr
      nlinarith only [mul_nonneg (show 0 ≤ 16*(t : ℝ)-1 by linarith) (Nat.cast_nonneg (α := ℝ) r)]
    have h2 := mul_nonneg (show 0 ≤ (t : ℝ)-3 by linarith) (Nat.cast_nonneg (α := ℝ) r)
    linarith
  rw [L.order_card h]
  push_cast
  rw [hpay]
  have hc' : (t : ℝ)*r-2*r ≤ (commonNbrs L.typedHost i u v).card := by
    have hcR : ((t*r-2*r : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hc
    simpa only [Nat.cast_sub htwo,Nat.cast_mul,Nat.cast_ofNat] using hcR
  exact hsmall.trans hc'

open TypedTriangle.Applications in
set_option maxHeartbeats 3000000 in
/-- The established physical octahedron gives an injective family of
order-six hinges for every pair of distinct permitted roots. -/
theorem hinges_six_card_ge_of_balanced (h : L.Balanced r) (ht : 5 ≤ t)
    (u v a b : V) (hab : a ≠ b)
    (hTa : IsAllowed L.typedHost leeModelTypes {u,v,a})
    (hTb : IsAllowed L.typedHost leeModelTypes {u,v,b}) :
    (r-5)^2 ≤ (hinges L.typedHost leeModelTypes u v a b 6).card := by
  obtain ⟨huv,hua,hva,ha⟩ := L.allowed_triple_data hTa
  obtain ⟨_,hub,hvb,hb⟩ := L.allowed_triple_data hTb
  let roots : Finset V := {u,v,a,b}
  let X := L.colourCandidates (L.colour u) {v,a,b} roots
  let Y (x : V) := L.colourCandidates (L.colour v) {u,a,b,x} (insert x roots)
  let P := X.sigma Y
  have h5 : 5*r ≤ t*r := Nat.mul_le_mul_right _ ht
  have hX : r-5 ≤ X.card := by
    have hh := L.colourCandidates_card_ge h (L.colour u) {v,a,b} roots
    have hleft : ({v,a,b} : Finset V).card * r ≤ 3*r :=
      Nat.mul_le_mul_right _ (by
        calc
          _ ≤ ({a,b} : Finset V).card+1 := card_insert_le _ _
          _ ≤ _ := by simp [card_pair hab])
    have hright : roots.card ≤ 4 := by simp [roots,huv.ne,hua.ne,hub.ne,hva.ne,hvb.ne,hab]
    change r-5 ≤ (L.colourCandidates (L.colour u) {v,a,b} roots).card
    omega
  have hY (x : V) : r-5 ≤ (Y x).card := by
    have hh := L.colourCandidates_card_ge h (L.colour v) {u,a,b,x} (insert x roots)
    have htriple : ({a,b,x} : Finset V).card ≤ 3 := by
      calc
        _ ≤ ({b,x} : Finset V).card+1 := card_insert_le _ _
        _ ≤ _ := by
          have hpair : ({b,x} : Finset V).card ≤ 2 :=
            (card_insert_le _ _).trans (by simp)
          omega
    have hleft : ({u,a,b,x} : Finset V).card * r ≤ 4*r :=
      Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by omega))
    have hright : (insert x roots).card ≤ 5 := by
      exact (card_insert_le _ _).trans (by simp [roots,huv.ne,hua.ne,hub.ne,hva.ne,hvb.ne,hab])
    change r-5 ≤ (L.colourCandidates (L.colour v) {u,a,b,x} (insert x roots)).card
    omega
  have hcount : (r-5)^2 ≤ P.card := by
    rw [show P.card = ∑ x ∈ X, (Y x).card from card_sigma X Y,pow_two]
    exact (Nat.mul_le_mul_right _ hX).trans
      ((by simp : X.card*(r-5) = ∑ _x ∈ X, (r-5)).le.trans
        (sum_le_sum (fun x _ => hY x)))
  have hdistinct (z : ↥P) :
      let x := z.val.1
      let y := z.val.2
      x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ x ≠ b ∧
        y ≠ u ∧ y ≠ v ∧ y ≠ a ∧ y ≠ b ∧ y ≠ x := by
    obtain ⟨hx,hy⟩ := mem_sigma.mp z.property
    have hx' := (L.mem_colourCandidates.mp hx).2.2
    have hy' := (L.mem_colourCandidates.mp hy).2.2
    have hx'' : z.val.1 ≠ u ∧ z.val.1 ≠ v ∧ z.val.1 ≠ a ∧ z.val.1 ≠ b := by
      simpa [roots,not_or] using hx'
    have hy'' : z.val.2 ≠ z.val.1 ∧ z.val.2 ≠ u ∧ z.val.2 ≠ v ∧ z.val.2 ≠ a ∧ z.val.2 ≠ b := by
      simpa [roots,not_or] using hy'
    rcases hx'' with ⟨hxu,hxv,hxa,hxb⟩
    rcases hy'' with ⟨hyx,hyu,hyv,hya,hyb⟩
    exact ⟨hxu,hxv,hxa,hxb,hyu,hyv,hya,hyb,hyx⟩
  let f (z : ↥P) : Fin 6 ↪ V := ⟨![u,v,a,b,z.val.1,z.val.2],by
    obtain ⟨hxu,hxv,hxa,hxb,hyu,hyv,hya,hyb,hyx⟩ := hdistinct z
    have huv' := huv.ne
    have hua' := hua.ne
    have hva' := hva.ne
    have hub' := hub.ne
    have hvb' := hvb.ne
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  let J (z : ↥P) := Octahedron.coreImage (f z)
  have hAllowed (z : ↥P) : ∀ T ∈ Octahedron.mode 2 3 ∪ Octahedron.mode 3 2,
      IsAllowed L.typedHost leeModelTypes (T.map (f z)) := by
    obtain ⟨hx,hy⟩ := mem_sigma.mp z.property
    obtain ⟨hxc,hxs,_⟩ := L.mem_colourCandidates.mp hx
    obtain ⟨hyc,hys,_⟩ := L.mem_colourCandidates.mp hy
    have hxv := (hxs v (by simp)).symm
    have hxa := (hxs a (by simp)).symm
    have hxb := (hxs b (by simp)).symm
    have huy := hys u (by simp)
    have hya := (hys a (by simp)).symm
    have hyb := (hys b (by simp)).symm
    have hxy := hys z.val.1 (by simp)
    intro T hT
    simp only [mem_union,Octahedron.mode,mem_insert,mem_singleton] at hT
    rcases hT with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals simp only [map_insert,map_singleton]
    · exact L.allowed_triple huy hua hya (by simpa [f,hyc] using ha)
    · exact L.allowed_triple hxv hxa hva (by simpa [f,hxc] using ha)
    · exact L.allowed_triple hxy hxb hyb (by simpa [f,hxc,hyc] using hb)
    · exact L.allowed_triple huy hub hyb (by simpa [f,hyc] using hb)
    · exact L.allowed_triple hxv hxb hvb (by simpa [f,hxc] using hb)
    · exact L.allowed_triple hxy hxa hya (by simpa [f,hxc,hyc] using ha)
  have hsub : univ.image J ⊆ hinges L.typedHost leeModelTypes u v a b 6 := by
    intro E hE
    obtain ⟨z,_,rfl⟩ := mem_image.mp hE
    have hhinge := Octahedron.hinge_of_modes L.typedHost leeModelTypes (f z) (hAllowed z)
    have hs := Octahedron.card_support_coreImage (f z)
    exact mem_filter.mpr ⟨mem_univ _,hhinge,hs⟩
  have hinj : Function.Injective J := by
    intro z z' he
    have hy : s((f z) 0,(f z) 5) ∈ J z := (Octahedron.edge_at_zero (f z) ((f z) 5)).mpr rfl
    have hx : s((f z) 1,(f z) 4) ∈ J z := (Octahedron.edge_at_one (f z) ((f z) 4)).mpr rfl
    rw [he] at hy hx
    have hy' : (f z) 5 = (f z') 5 := (Octahedron.edge_at_zero (f z') ((f z) 5)).mp hy
    have hx' : (f z) 4 = (f z') 4 := (Octahedron.edge_at_one (f z') ((f z) 4)).mp hx
    apply Subtype.ext
    exact Sigma.ext (show z.val.1 = z'.val.1 from hx') (heq_of_eq (show z.val.2 = z'.val.2 from hy'))
  have hc : (univ.image J).card = P.card := by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  exact hcount.trans (hc ▸ card_le_card hsub)

theorem hingeCond_of_balanced (h : L.Balanced r) (ht : 5 ≤ t) (hr : 10 ≤ r) :
    HingeCond L.typedHost leeModelTypes (1/(64*(t : ℝ)^2)) 6 := by
  intro u v a b hab hTa hTb
  refine ⟨6,le_rfl,le_rfl,?_⟩
  have hhinges := L.hinges_six_card_ge_of_balanced h ht u v a b hab hTa hTb
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have hpay : (1/(64*(t : ℝ)^2))*(4*((t : ℝ)*r))^2 = (r : ℝ)^2/4 := by
    field_simp
    <;> ring
  have hr5 : (5 : ℕ) ≤ r := by omega
  have hbound : (r : ℝ)^2/4 ≤ ((r-5 : ℕ) : ℝ)^2 := by
    rw [Nat.cast_sub hr5,Nat.cast_ofNat]
    nlinarith only [hr',sq_nonneg ((r : ℝ)-10)]
  norm_num only [Nat.reduceSub,L.order_card h,Nat.cast_mul,Nat.cast_ofNat]
  rw [hpay]
  exact hbound.trans (by exact_mod_cast hhinges)

theorem degree_of_balanced (h : L.Balanced r) (ht : 1 ≤ t) (u : V) :
    L.graph.degree u = 4*r*(t-1) := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset V)) (L.graph.Adj u)
  rw [L.closed_missing_card h u,card_univ,L.order_card h] at hc
  have he : 4*(t*r) = 4*r*(t-1)+4*r := by
    calc
      4*(t*r) = 4*r*((t-1)+1) := by rw [Nat.sub_add_cancel ht]; ring
      _ = _ := by rw [mul_add,mul_one]
  rw [he] at hc
  rw [← L.graph.card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  exact Nat.add_right_cancel hc

theorem edge_card_of_balanced (h : L.Balanced r) (ht : 1 ≤ t) :
    L.graph.edgeFinset.card = 8*(r^2*t*(t-1)) := by
  have hs := SimpleGraph.sum_degrees_eq_twice_card_edges L.graph
  simp_rw [L.degree_of_balanced h ht,sum_const,card_univ,L.order_card h,nsmul_eq_mul] at hs
  change 4*(t*r)*(4*r*(t-1)) = 2*L.graph.edgeFinset.card at hs
  have hn : 4*(t*r)*(4*r*(t-1)) = 2*(8*(r^2*t*(t-1))) := by ring
  rw [hn] at hs
  omega

/-- Every decomposition of a balanced Lee model satisfies the numerical
divisibility criterion, independently of the relative partitions. -/
theorem three_dvd_of_decomposition (h : L.Balanced r) (ht : 1 ≤ t)
    {D : Finset (Finset V)}
    (hD : IsDecomposition L.typedHost leeModelTypes (edges L.typedHost) D) :
    3 ∣ r^2*t*(t-1) := by
  have hx := congrArg Finset.card hD.2.2
  rw [card_biUnion hD.2.1,L.typed_edges_eq,L.edge_card_of_balanced h ht] at hx
  have hsum : (∑ T ∈ D, (triEdges T).card) = 3*D.card := by
    calc
      _ = ∑ _T ∈ D, (3 : ℕ) := sum_congr rfl
        (fun T hT => card_triEdges_three (hD.1 T hT).1)
      _ = _ := by simp [mul_comm]
  rw [hsum] at hx
  omega

end LeeBlockLabels

#print axioms LeeBlockLabels.colourCandidates_card_ge
#print axioms LeeBlockLabels.allowed_iff_mem_model
#print axioms LeeBlockLabels.commonNbrCond_of_balanced
#print axioms LeeBlockLabels.hingeCond_of_balanced
#print axioms LeeBlockLabels.three_dvd_of_decomposition

end
end DLP.PaperC
