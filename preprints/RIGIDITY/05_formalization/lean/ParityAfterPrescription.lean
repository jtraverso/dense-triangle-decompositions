import FaceAvoidance

namespace DenseTriangleExtensions
open DLP DLP.Round14 DLP.Round15 TypedTriangle Finset SimpleGraph
open Classical

noncomputable section

private abbrev permitted {V : Type*} [Fintype V] (C : Complex V) :=
  lattice (TypedEncoding.host C) (TypedEncoding.types C)

private abbrev ordinary {V : Type*} [Fintype V] (C : Complex V) :=
  Trades.faceLattice (C.graph.cliqueFinset 3)

private theorem odd_edge_survives {V : Type*} {old new : V → V → Prop}
    (sub : ∀ u v, new u v → old u v)
    (common : ∀ u v, ∃ z, new u z ∧ new v z)
    (q : V → V → ZMod 4)
    (tri : ∀ u v z, old u v → old u z → old v z → q u v + q u z + q v z = 0)
    (odd : ∃ u v, old u v ∧ q u v ≠ 0) :
    ∃ u v, new u v ∧ q u v ≠ 0 := by
  by_contra! all
  obtain ⟨u,v,huv,hu⟩ := odd
  obtain ⟨z,huz,hvz⟩ := common u v
  have h := tri u v z huv (sub u z huz) (sub v z hvz)
  exact hu (by simpa [all u z huz,all v z hvz] using h)

private theorem kernel_of_small_index {M : Type*} [AddCommGroup M]
    (L : Submodule ℤ M) [Finite (M ⧸ L)] (size : Nat.card (M ⧸ L) ≤ 2)
    (p : M →ₗ[ℤ] ZMod 4) (zero : ∀ x ∈ L, p x = 0)
    (w : M) (hw : p w ≠ 0) (x : M) : p x = 0 ↔ x ∈ L := by
  let _ := Fintype.ofFinite (M ⧸ L)
  have bound : Fintype.card (M ⧸ L) ≤ 2 := by simpa only [← Nat.card_eq_fintype_card] using size
  refine ⟨?_, zero x⟩
  intro hx
  by_contra hl
  have nx : L.mkQ x ≠ 0 := fun h => hl ((Submodule.Quotient.mk_eq_zero L).mp h)
  have nw : L.mkQ w ≠ 0 := fun h => hw (zero w ((Submodule.Quotient.mk_eq_zero L).mp h))
  have eq := nonzero_unique bound nx nw
  have diff : L.mkQ (x-w) = 0 := by rw [map_sub,eq,sub_self]
  have z := zero _ ((Submodule.Quotient.mk_eq_zero L).mp diff)
  rw [map_sub,hx,zero_sub,neg_eq_zero] at z
  exact hw z

private theorem face_zero {V : Type*} [Fintype V] (C : Complex V)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (zero : ∀ T ∈ C.faces, p (ind (triEdges T)) = 0)
    (x : Sym2 V → ℤ) (hx : x ∈ permitted C) : p x = 0 := by
  have sub : permitted C ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    exact zero T ((TypedEncoding.isAllowed_iff C T).mp hT)
  exact sub hx

/-- A mod-four character survives restriction to a dense spanning subgraph.
Its kernel on the surviving ordinary lattice is the permitted lattice. -/
theorem sparse_character_kernel {V : Type*} [Fintype V] (C J : Complex V)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (graph : J.graph ≤ C.graph) (faces : J.faces ⊆ C.faces)
    (zero : ∀ T ∈ C.faces, p (ind (triEdges T)) = 0)
    (even : ∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2)
    (odd : ∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0)
    {d₁ : ℝ} (degree : ∀ u, (1-d₁)*J.order ≤ J.degree u)
    (space : 0 < (1-4*d₁)*J.order)
    (finite : Finite (LatticeQuotient J)) (size : Nat.card (LatticeQuotient J) ≤ 2) :
    (∃ u v, J.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) ∧
      ∀ x ∈ ordinary J, p x = 0 ↔ x ∈ permitted J := by
  let q (u v : V) := (6 : ℤ) • p (Trades.edgeVector u v)
  have common (u v : V) : ∃ z, J.graph.Adj u z ∧ J.graph.Adj v z := by
    obtain ⟨z,h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
      (space.trans_le (Round14.common_four_card_lower J degree u v u v)))
    simp only [mem_inter,J.mem_nbrs] at h
    exact ⟨z,h.1.1,h.1.2⟩
  have tri (u v z : V) (huv : C.graph.Adj u v) (huz : C.graph.Adj u z)
      (hvz : C.graph.Adj v z) : q u v + q u z + q v z = 0 := by
    have ht := even {u,v,z} (is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
    change p (Trades.triangleVector u v z) = 0 ∨ p (Trades.triangleVector u v z) = 2 at ht
    have hx : (6 : ℤ) • p (Trades.triangleVector u v z) = 0 := by
      rcases ht with h | h
      · rw [h,smul_zero]
      · rw [h]
        decide
    rw [Trades.triangleVector_eq huv.ne huz.ne hvz.ne,map_add,map_add,smul_add,smul_add] at hx
    exact hx
  have survive := odd_edge_survives (fun _ _ h => graph h) common q tri odd
  refine ⟨survive,?_⟩
  obtain ⟨u,v,huv,hq⟩ := survive
  obtain ⟨P,N,_,hP,hN,eq⟩ := Round15.base_edge_certificate J degree space huv
  let B := ordinary J
  have mem (ts : List (Finset V)) (h : ∀ t ∈ ts, J.graph.IsNClique 3 t) :
      (ts.map fun t => ind (triEdges t)).sum ∈ B := by
    induction ts with
    | nil => exact B.zero_mem
    | cons t ts ih =>
      exact B.add_mem (Submodule.subset_span ⟨t,mem_cliqueFinset_iff.mpr
        (h t List.mem_cons_self),rfl⟩) (ih (fun T hT => h T (List.mem_cons_of_mem t hT)))
  let w : B := ⟨(6 : ℤ) • Trades.edgeVector u v,eq ▸ B.sub_mem (mem P hP) (mem N hN)⟩
  let L := (permitted J).comap B.subtype
  let _ : Finite (B ⧸ L) := finite
  have hz : ∀ f ∈ L, (p.comp B.subtype) f = 0 := fun f hf =>
    face_zero J p (fun t ht => zero t (faces ht)) f.val hf
  have hw : (p.comp B.subtype) w ≠ 0 := by
    change p ((6 : ℤ) • Trades.edgeVector u v) ≠ 0
    rwa [map_smul]
  intro x hx
  exact kernel_of_small_index L size (p.comp B.subtype) hz w hw ⟨x,hx⟩

/-- After enlarging the permitted face set on the same skeleton, one
nonzero face kills the surviving index-two obstruction. -/
theorem restore_character_face {V : Type*} [Fintype V] (J H : Complex V)
    (graph : H.graph = J.graph) (faces : J.faces ⊆ H.faces)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (test : ∀ x ∈ ordinary J, p x = 0 ↔ x ∈ permitted J)
    (finite : Finite (LatticeQuotient J)) (size : Nat.card (LatticeQuotient J) ≤ 2)
    (x : Sym2 V → ℤ) (hx : x ∈ ordinary J) :
    x ∈ permitted H ↔ p x = 0 ∨ ∃ T ∈ H.faces, p (ind (triEdges T)) ≠ 0 := by
  have mono : permitted J ≤ permitted H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    exact Submodule.subset_span ⟨T,(TypedEncoding.isAllowed_iff H T).mpr
      (faces ((TypedEncoding.isAllowed_iff J T).mp hT)),rfl⟩
  constructor
  · intro h
    by_cases hT : ∃ T ∈ H.faces, p (ind (triEdges T)) ≠ 0
    · exact Or.inr hT
    · push Not at hT
      exact Or.inl (face_zero H p hT x h)
  · rintro (hz | ⟨T,hT,ht⟩)
    · exact mono ((test x hx).mp hz)
    · by_cases hz : p x = 0
      · exact mono ((test x hx).mp hz)
      let B := ordinary J
      let L := (permitted J).comap B.subtype
      let _ : Finite (B ⧸ L) := finite
      let _ := Fintype.ofFinite (B ⧸ L)
      have bound : Fintype.card (B ⧸ L) ≤ 2 := by
        simpa only [← Nat.card_eq_fintype_card] using size
      have hb : ind (triEdges T) ∈ B := by
        apply Submodule.subset_span
        refine ⟨T,mem_cliqueFinset_iff.mpr ?_,rfl⟩
        rw [← graph]
        exact H.face_valid T hT
      let a : B := ⟨x,hx⟩
      let b : B := ⟨ind (triEdges T),hb⟩
      have na : L.mkQ a ≠ 0 := fun h => hz ((test x hx).mpr
        ((Submodule.Quotient.mk_eq_zero L).mp h))
      have nb : L.mkQ b ≠ 0 := fun h => ht ((test _ hb).mpr
        ((Submodule.Quotient.mk_eq_zero L).mp h))
      have eq := nonzero_unique bound na nb
      have diff : L.mkQ (a-b) = 0 := by rw [map_sub,eq,sub_self]
      have hd : x - ind (triEdges T) ∈ permitted J :=
        (Submodule.Quotient.mk_eq_zero L).mp diff
      have hcol : ind (triEdges T) ∈ permitted H :=
        Submodule.subset_span ⟨T,(TypedEncoding.isAllowed_iff H T).mpr hT,rfl⟩
      simpa only [sub_add_cancel] using (permitted H).add_mem (mono hd) hcol

/-- Test the full residual design directly. The old complex and its
character are fixed. J is the surviving old complex and H has the same
skeleton with any additional permitted faces. -/
theorem paperA_residual_parity (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C J H : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      J.Dense d₁ d₂ → H.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1-σ →
      J.graph ≤ C.graph → J.faces ⊆ C.faces → H.graph = J.graph → J.faces ⊆ H.faces →
      ∀ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
        (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) →
        (∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2) →
        (∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) →
        OrdinaryArithmetic J.graph (ind (edges (TypedEncoding.host H))) →
        ((∃ D, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) D) ↔
          p (ind (edges (TypedEncoding.host H))) = 0 ∨
            ∃ T ∈ H.faces, p (ind (triEdges T)) ≠ 0) := by
  obtain ⟨N,hN⟩ := paperA_integral_triangle_decomposition σ hσ
  refine ⟨max N (54*10^9),?_⟩
  intro n C J H d₁ d₂ hn hj hh h₁ h₂ reg gj fj gh fh p zero even odd arith
  have hn' := (Nat.le_max_left ..).trans hn
  have index := (hN n J hn' hj h₁ h₂ reg).1
  have hnJ : (54*10^9 : ℝ) ≤ J.order := by
    unfold Complex.order
    simpa only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((54*10^9 : ℕ) : ℝ) ≤ (n : ℝ) by
        exact_mod_cast (Nat.le_max_right N (54*10^9)).trans hn)
  have weight : 637*d₁+500*d₂ ≤ 137 := by
    norm_num [OptimizedAnalytic.alpha,OptimizedAnalytic.beta] at reg
    linarith
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hj' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) J d₁ d₂ :=
    hinst ▸ hj
  have room := (density_ordinary_inputs J hj' h₂ weight hnJ).1
  obtain ⟨_,test⟩ :=
    sparse_character_kernel C J p gj fj zero even odd hj.degree (by linarith) index.1 index.2
  have target := (ordinary_span_iff_arithmetic J hj' h₂ weight hnJ _).mpr arith
  exact ((hN n H hn' hh h₁ h₂ reg).2.2).trans
    (restore_character_face J H gh fh p test index.1 index.2 _ target)

private theorem even_edges_annihilate {V : Type*} [Fintype V] (C : Complex V)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (room : 5 < (1-4*d₁-3*d₂)*C.order)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (zero : ∀ T ∈ C.faces, p (ind (triEdges T)) = 0)
    (all : ∀ u v, C.graph.Adj u v → (6 : ℤ) • p (Trades.edgeVector u v) = 0) :
    ordinary C ≤ p.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  refine (LinearMap.mem_ker (f := p)).mpr ?_
  change p (Trades.triangleVector u v w) = 0
  have count := partner_row_card C hd (a:=u) (b:=v) (c:=w) (x:=w) (y:=u)
    huv huw.symm hvw.symm
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((sub_pos.mpr room).trans_le count))
  have links : (z ∈ C.link u v ∧ z ∈ C.link w u) ∧ z ∈ C.link w v := by
    simpa only [mem_inter] using (mem_sdiff.mp hz).1
  have f₁ := C.mem_link.mp links.1.1
  have f₂ := C.mem_link.mp links.1.2
  have f₃ := C.mem_link.mp links.2
  obtain ⟨_,huz,hvz⟩ := C.tri_adj f₁
  obtain ⟨_,hwz,_⟩ := C.tri_adj f₂
  have z₁ : p (Trades.triangleVector u v z) = 0 := zero _ f₁
  have z₂ : p (Trades.triangleVector u w z) = 0 := by
    simpa only [Trades.triangleVector,Finset.insert_comm] using zero _ f₂
  have z₃ : p (Trades.triangleVector v w z) = 0 := by
    simpa only [Trades.triangleVector,Finset.insert_comm] using zero _ f₃
  have twice (i j : V) (h : C.graph.Adj i j) :
      (2 : ℤ) • p (Trades.edgeVector i j) = 0 :=
    (show ∀ c : ZMod 4, (6 : ℤ) • c = 0 → (2 : ℤ) • c = 0 by decide) _ (all i j h)
  calc
    _ = p (Trades.triangleVector u v w) + p (Trades.triangleVector u v z) +
        p (Trades.triangleVector u w z) + p (Trades.triangleVector v w z) := by
      rw [z₁,z₂,z₃]
      abel
    _ = (2 : ℤ) • p (Trades.edgeVector u v) + (2 : ℤ) • p (Trades.edgeVector u w) +
        (2 : ℤ) • p (Trades.edgeVector u z) + (2 : ℤ) • p (Trades.edgeVector v w) +
        (2 : ℤ) • p (Trades.edgeVector v z) + (2 : ℤ) • p (Trades.edgeVector w z) := by
      rw [Trades.triangleVector_eq huv.ne huw.ne hvw.ne,
          Trades.triangleVector_eq huv.ne huz.ne hvz.ne,
          Trades.triangleVector_eq huw.ne huz.ne hwz.ne,
          Trades.triangleVector_eq hvw.ne hvz.ne hwz.ne]
      simp only [map_add,two_zsmul]
      abel
    _ = 0 := by
      simp only [twice _ _ huv,twice _ _ huw,twice _ _ huz,twice _ _ hvw,
        twice _ _ hvz,twice _ _ hwz,add_zero]

/-- An index-two dense base provides an ambient character and an odd
coefficient. The three permitted sides of a tetrahedron would force
the ordinary base to vanish if all coefficients were even. -/
theorem paperA_original_odd_character (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1-σ →
      Nontrivial (LatticeQuotient C) →
      ∃ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
        (∀ x ∈ ordinary C, p x = 0 ↔ x ∈ permitted C) ∧
        (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) ∧
        (∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2) ∧
        (∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) := by
  obtain ⟨N,hN⟩ := paperA_integral_triangle_decomposition σ hσ
  refine ⟨max N 100,?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ reg hnt
  obtain ⟨a,ha⟩ := (hN n C ((Nat.le_max_left ..).trans hn) hd h₁ h₂ reg).2.1 hnt
  let p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4 :=
    { toFun := fun x => a (fun e => x e.val)
      map_add' := fun x y => by exact a.map_add _ _
      map_smul' := fun k x => by exact a.map_smul _ _ }
  have test (x : Sym2 (Fin n) → ℤ) (hx : x ∈ ordinary C) :
      p x = 0 ↔ x ∈ permitted C := (ha x (ordinary_span_arithmetic C hx)).1
  have even (T : Finset (Fin n)) (hT : C.graph.IsNClique 3 T) :
      p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2 :=
    (ha _ (clique_vector_arithmetic hT)).2
  have zero (T : Finset (Fin n)) (hT : T ∈ C.faces) : p (ind (triEdges T)) = 0 :=
    (ha _ (clique_vector_arithmetic (C.face_valid T hT))).1.mpr
      (Submodule.subset_span ⟨T,(TypedEncoding.isAllowed_iff C T).mpr hT,rfl⟩)
  refine ⟨p,test,zero,even,?_⟩
  by_contra! all
  have hinst : instDecidableEqFin n = (fun i j : Fin n => Classical.propDecidable (i = j)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun i j => Classical.propDecidable (i = j)) C d₁ d₂ :=
    hinst ▸ hd
  have room : 5 < (1-4*d₁-3*d₂)*C.order := by
    have ord : (100:ℝ) ≤ C.order := by
      unfold Complex.order
      simpa only [Fintype.card_fin] using (show (100:ℝ) ≤ n by
        exact_mod_cast (Nat.le_max_right N 100).trans hn)
    norm_num [OptimizedAnalytic.alpha,OptimizedAnalytic.beta] at reg
    have frac : (1/10:ℝ) ≤ 1-4*d₁-3*d₂ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr frac) (by linarith : 0 ≤ C.order)]
  have annihilates := even_edges_annihilate C hd' room p zero all
  let B := ordinary C
  let L := (permitted C).comap B.subtype
  have hnt' : Nontrivial (B ⧸ L) := hnt
  let _ := hnt'
  obtain ⟨b,hb⟩ := exists_ne (0 : B ⧸ L)
  obtain ⟨x,rfl⟩ := L.mkQ_surjective b
  exact hb ((Submodule.Quotient.mk_eq_zero L).mpr
    ((test x.val x.property).mp (annihilates x.property)))

end
end DenseTriangleExtensions

#print axioms DenseTriangleExtensions.sparse_character_kernel
#print axioms DenseTriangleExtensions.restore_character_face
#print axioms DenseTriangleExtensions.paperA_residual_parity
#print axioms DenseTriangleExtensions.paperA_original_odd_character
