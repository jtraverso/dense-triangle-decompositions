import Mathlib
import R14HostSlices
import PaperAIntegralTriangleDecomposition

namespace DenseTriangleExtensions

/-- A common neighbour for any four vertices permits integration of a triangle
cocycle along paths of length two from a fixed vertex. -/
theorem triangle_cocycle_cut {V A : Type*} [AddCommGroup A]
    (adj : V → V → Prop) (q : V → V → A) (root : V)
    (common : ∀ a b c d, ∃ z, adj a z ∧ adj b z ∧ adj c z ∧ adj d z)
    (triangle : ∀ a b z, adj a b → adj a z → adj b z → q a b = q a z - q b z) :
    ∃ t : V → A, ∀ u v, adj u v → q u v = t u - t v := by
  classical
  choose h hh using fun v => common v root v root
  let t (v : V) := q v (h v) - q root (h v)
  have via (v x : V) (hv : adj v x) (hr : adj root x) :
      t v = q v x - q root x := by
    obtain ⟨z,hvz,hrz,hxz,hhz⟩ := common v root x (h v)
    dsimp [t]
    rw [triangle v (h v) z (hh v).1 hvz hhz,
        triangle root (h v) z (hh v).2.1 hrz hhz,
        triangle v x z hv hvz hxz, triangle root x z hr hrz hxz]
    abel
  refine ⟨t,fun u v huv => ?_⟩
  obtain ⟨z,huz,hvz,hrz,_⟩ := common u v root root
  rw [via u z huz hrz, via v z hvz hrz, triangle u v z huv huz hvz]
  abel

/-- Unordered sides are unique for a given edge cut. -/
theorem cut_unique {V A : Type*} [AddCommGroup A] (adj : V → V → Prop) (root : V)
    (common : ∀ u v, ∃ z, adj u z ∧ adj v z) {t s : V → A}
    (same : ∀ u v, adj u v → t u - t v = s u - s v) :
    ∀ v, t v - s v = t root - s root := by
  intro v
  obtain ⟨z,hv,hr⟩ := common v root
  have step (w : V) (hw : adj w z) : t w - s w = t z - s z := by
    calc
      _ = (t w - t z) - (s w - s z) + (t z - s z) := by abel
      _ = _ := by rw [same w z hw]; abel
  exact (step v hv).trans (step root hr).symm

/-- Integral lifts of the six edge weights on a tetrahedron. The three
permitted sides have sums divisible by four. The base has bit equal to
the parity of the four vertex labels. -/
theorem read_triangle (a b c d ab ac ad bc bd cd : ℤ)
    (hab : 2 ∣ ab-a-b) (hac : 2 ∣ ac-a-c) (had : 2 ∣ ad-a-d)
    (hbc : 2 ∣ bc-b-c) (hbd : 2 ∣ bd-b-d) (hcd : 2 ∣ cd-c-d)
    (h₁ : 4 ∣ ab+ad+bd) (h₂ : 4 ∣ ac+ad+cd) (h₃ : 4 ∣ bc+bd+cd) :
    4 ∣ (ab+ac+bc)-2*(a+b+c+d) := by
  obtain ⟨i,hi⟩ := hab
  obtain ⟨j,hj⟩ := hac
  obtain ⟨k,hk⟩ := had
  obtain ⟨l,hl⟩ := hbc
  obtain ⟨m,hm⟩ := hbd
  obtain ⟨o,ho⟩ := hcd
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  refine ⟨a+b+c+d+i+j+k+l+m+o-x-y-z,?_⟩
  linarith

/-- In an order-at-most-two quotient, two nonzero elements coincide. -/
theorem nonzero_unique {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (bound : Fintype.card Q ≤ 2) {x y : Q} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  classical
  by_contra h
  have hsize : ({0,x,y} : Finset Q).card = 3 := by
    simp [h,Ne.symm hx,Ne.symm hy]
  have := Finset.card_le_univ ({0,x,y} : Finset Q)
  omega

/-- Deleting two faces cannot create two individually indispensable
generators if the common deletion has quotient of order at most two. -/
theorem restore_one {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (bound : Fintype.card Q ≤ 2) (x y : Q) :
    x+y=0 ∨ x+y=x ∨ x+y=y := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  by_cases hz : x+y=0
  · exact Or.inl hz
  exact Or.inr (Or.inl (nonzero_unique bound hz hx))

/-- If forbidding a family leaves index at most two, restoring a single
column suffices to recover membership of the target vector. -/
theorem one_column {A I : Type*} [AddCommGroup A] (N : Submodule ℤ A)
    [Fintype (A ⧸ N)] (bound : Fintype.card (A ⧸ N) ≤ 2)
    (f : I → A) (s : Set I) (b : A)
    (full : b ∈ N ⊔ Submodule.span ℤ (f '' s)) :
    b ∈ N ∨ ∃ i ∈ s, b - f i ∈ N := by
  classical
  by_cases hb : b ∈ N
  · exact Or.inl hb
  have has : ∃ i ∈ s, f i ∉ N := by
    by_contra! all
    have le : N ⊔ Submodule.span ℤ (f '' s) ≤ N := by
      refine sup_le le_rfl (Submodule.span_le.mpr ?_)
      rintro _ ⟨i,hi,rfl⟩
      exact all i hi
    exact hb (le full)
  obtain ⟨i,hi,hf⟩ := has
  have bne : N.mkQ b ≠ 0 := by simpa [Submodule.mkQ_apply] using hb
  have fne : N.mkQ (f i) ≠ 0 := by simpa [Submodule.mkQ_apply] using hf
  have eq := nonzero_unique bound bne fne
  have zero : N.mkQ (b - f i) = 0 := by rw [map_sub,eq,sub_self]
  exact Or.inr ⟨i,hi,by simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using zero⟩

/-- Count incidences between full designs and prescribed m-subsets. -/
theorem extension_sum {T : Type*} [DecidableEq T] (designs : Finset (Finset T))
    (packs : Finset (Finset T)) (m b : ℕ)
    (size : ∀ D ∈ designs, D.card = b)
    (subpacks : ∀ D ∈ designs, packs.filter (fun P => P ⊆ D) = D.powersetCard m) :
    ∑ P ∈ packs, (designs.filter (fun D => P ⊆ D)).card =
      designs.card * b.choose m := by
  classical
  calc
    _ = ∑ P ∈ packs, ∑ D ∈ designs, (if P ⊆ D then 1 else 0 : ℕ) := by simp
    _ = ∑ D ∈ designs, ∑ P ∈ packs, (if P ⊆ D then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ D ∈ designs, b.choose m := by
      apply Finset.sum_congr rfl
      intro D hD
      simpa [size D hD] using congrArg Finset.card (subpacks D hD)
    _ = _ := by simp

end DenseTriangleExtensions

namespace DenseTriangleExtensions
open DLP Finset

/-- A host-level form of the cut theorem for a mod-four edge representative.
Ordinary triangles have even weight, and permitted faces have weight zero
modulo four. The common-neighbour bounds come from the existing A development. -/
theorem host_cut_readout {V : Type*} [Fintype V] [DecidableEq V]
    (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    (four : 0 < (1-4*d₁)*C.order) (room : 5 < (1-4*d₁-3*d₂)*C.order)
    (root : V) (w : V → V → ℤ) (symm : ∀ u v, w u v = w v u)
    (even : ∀ a b c, C.graph.Adj a b → C.graph.Adj a c → C.graph.Adj b c →
      2 ∣ w a b + w a c + w b c)
    (allowed : ∀ a b z, z ∈ C.link a b → 4 ∣ w a b + w a z + w b z) :
    ∃ t : V → ZMod 2,
      (∀ u v, C.graph.Adj u v → (w u v : ZMod 2) = t u - t v) ∧
      ∀ a b c, C.graph.Adj a b → C.graph.Adj a c → C.graph.Adj b c →
        ∃ z, z ∈ C.link a b ∧ z ∈ C.link c a ∧ z ∈ C.link c b ∧
          4 ∣ w a b + w a c + w b c - 2*((t a).val+(t b).val+(t c).val+(t z).val : ℤ) := by
  have common (a b c d : V) : ∃ z, C.graph.Adj a z ∧ C.graph.Adj b z ∧
      C.graph.Adj c z ∧ C.graph.Adj d z := by
    have pos := four.trans_le (Round14.common_four_card_lower C hd.degree a b c d)
    obtain ⟨z,h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp pos)
    simp only [Finset.mem_inter,C.mem_nbrs] at h
    exact ⟨z,h.1.1,h.1.2,h.2.1,h.2.2⟩
  have tri (a b c : V) (ab : C.graph.Adj a b) (ac : C.graph.Adj a c) (bc : C.graph.Adj b c) :
      (w a b : ZMod 2) = (w a c : ZMod 2) - (w b c : ZMod 2) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even a b c ab ac bc)
    have h : (w a b : ZMod 2) + ((w a c : ZMod 2) + (w b c : ZMod 2)) = 0 := by
      simpa [add_assoc] using hz
    have read : ∀ i j k : ZMod 2, i+(j+k)=0 → i=j-k := by decide
    exact read _ _ _ h
  obtain ⟨t,ht⟩ := triangle_cocycle_cut C.graph.Adj (fun a b => (w a b : ZMod 2)) root common tri
  refine ⟨t,ht,?_⟩
  intro a b c ab ac bc
  have bound := Round14.partner_row_card C hd (a:=a) (b:=b) (c:=c) (x:=c) (y:=a)
    ab ac.symm bc.symm
  have pos := (sub_pos.mpr room).trans_le bound
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp pos)
  obtain ⟨⟨haz,hcz⟩,hbz⟩ := (show (_ ∧ _) ∧ _ from by
    simpa only [Finset.mem_inter] using (Finset.mem_sdiff.mp hz).1)
  refine ⟨z,haz,hcz,hbz,?_⟩
  have edge (u v : V) (adj : C.graph.Adj u v) : (2:ℤ) ∣ w u v - (t u).val - (t v).val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    simp only [ZMod.natCast_zmod_val,ht u v adj]
    calc
      _ = -(t v) - t v := by abel
      _ = 0 := (show ∀ x : ZMod 2, -x-x=0 by decide) (t v)
  have az := (C.mem_common.mp (C.link_subset_common a b haz)).1
  have bz := (C.mem_common.mp (C.link_subset_common a b haz)).2
  have cz := (C.mem_common.mp (C.link_subset_common c a hcz)).1
  apply read_triangle _ _ _ _ _ _ _ _ _ _
    (edge _ _ ab) (edge _ _ ac) (edge _ _ az) (edge _ _ bc) (edge _ _ bz) (edge _ _ cz)
    (allowed _ _ _ haz)
  · simpa only [symm c a,add_assoc,add_comm,add_left_comm] using allowed _ _ _ hcz
  · simpa only [symm c b,add_assoc,add_comm,add_left_comm] using allowed _ _ _ hbz

end DenseTriangleExtensions
#print axioms DenseTriangleExtensions.triangle_cocycle_cut
#print axioms DenseTriangleExtensions.cut_unique
#print axioms DenseTriangleExtensions.read_triangle
#print axioms DenseTriangleExtensions.restore_one
#print axioms DenseTriangleExtensions.one_column
#print axioms DenseTriangleExtensions.extension_sum
#print axioms DenseTriangleExtensions.host_cut_readout

namespace DenseTriangleExtensions
open DLP Round14 Round15 TypedTriangle Finset SimpleGraph

/-- Under Paper A's actual hypotheses, an ordinary triangle belongs to
the permitted integer lattice exactly when its four labels have even sum. -/
theorem paperA_cut_membership (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
    C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
    d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1-σ →
    Nontrivial (LatticeQuotient C) →
    ∃ t : Fin n → ZMod 2, ∀ a b c, C.graph.Adj a b → C.graph.Adj a c → C.graph.Adj b c →
      ∃ z, z ∈ C.link a b ∧ z ∈ C.link c a ∧ z ∈ C.link c b ∧
        (Trades.triangleVector a b c ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) ↔
          (2:ℤ) ∣ ((t a).val+(t b).val+(t c).val+(t z).val : ℤ)) := by
  classical
  obtain ⟨N,hA⟩ := paperA_integral_triangle_decomposition σ hσ
  refine ⟨max N 100,?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ reg hnt
  obtain ⟨p,hp⟩ := (hA n C ((Nat.le_max_left ..).trans hn) hd h₁ h₂ reg).2.1 hnt
  let edge (a b : Fin n) := fun e : ↥C.graph.edgeFinset => Trades.edgeVector a b e.val
  let w (a b : Fin n) : ℤ := (p (edge a b)).val
  have sym (a b : Fin n) : w a b = w b a := by
    dsimp [w,edge,Trades.edgeVector]
    rw [show s(a,b) = s(b,a) from Sym2.eq_swap]
  have coeff (a b c : Fin n) (ab : C.graph.Adj a b) (ac : C.graph.Adj a c) (bc : C.graph.Adj b c) :
      ((w a b+w a c+w b c : ℤ) : ZMod 4) =
        p (fun e : ↥C.graph.edgeFinset => Trades.triangleVector a b c e.val) := by
    have vec : (fun e : ↥C.graph.edgeFinset => Trades.triangleVector a b c e.val) =
        edge a b + edge a c + edge b c := by
      rw [Trades.triangleVector_eq ab.ne ac.ne bc.ne]
      rfl
    simp [vec,w]
  have rule (a b c : Fin n) (ab : C.graph.Adj a b) (ac : C.graph.Adj a c) (bc : C.graph.Adj b c) :=
    hp (Trades.triangleVector a b c) (by
      have hc : C.graph.IsNClique 3 ({a,b,c} : Finset (Fin n)) := is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩
      unfold Trades.triangleVector
      convert! clique_vector_arithmetic hc using 1
      congr!)
  have even (a b c : Fin n) (ab : C.graph.Adj a b) (ac : C.graph.Adj a c) (bc : C.graph.Adj b c) :
      (2:ℤ) ∣ w a b+w a c+w b c := by
    rcases (rule a b c ab ac bc).2 with h|h
    · have eq := (coeff a b c ab ac bc).trans h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp eq
      omega
    · have eq := (coeff a b c ab ac bc).trans h
      have zero : ((w a b+w a c+w b c-2 : ℤ) : ZMod 4) = 0 := by
        rw [Int.cast_sub,eq]; norm_num
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp zero
      omega
  have test (a b c : Fin n) (ab : C.graph.Adj a b) (ac : C.graph.Adj a c) (bc : C.graph.Adj b c) :
      (4:ℤ) ∣ w a b+w a c+w b c ↔
        Trades.triangleVector a b c ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).symm.trans ?_
    rw [coeff a b c ab ac bc]
    exact (rule a b c ab ac bc).1
  have allowed (a b z : Fin n) (hz : z ∈ C.link a b) : 4 ∣ w a b+w a z+w b z := by
    have hh := C.mem_link.mp hz
    obtain ⟨ab,az,bz⟩ := C.tri_adj hh
    apply (test a b z ab az bz).mpr
    apply Submodule.subset_span
    refine ⟨{a,b,z},(TypedEncoding.isAllowed_iff C _).mpr hh,?_⟩
    unfold Trades.triangleVector
    congr!
  have h100 : 100 ≤ n := (Nat.le_max_right ..).trans hn
  have ord : (100:ℝ) ≤ C.order := by
    unfold Complex.order
    simpa only [Fintype.card_fin] using (show (100:ℝ) ≤ n by exact_mod_cast h100)
  norm_num [OptimizedAnalytic.alpha,OptimizedAnalytic.beta] at reg
  have frac : (1/10:ℝ) ≤ 1-4*d₁-3*d₂ := by linarith
  have room : 5 < (1-4*d₁-3*d₂)*C.order := by
    nlinarith [mul_nonneg (sub_nonneg.mpr frac) (by linarith : 0 ≤ C.order)]
  have four : 0 < (1-4*d₁)*C.order := mul_pos (by linarith) (by linarith)
  obtain ⟨t,_,read⟩ := host_cut_readout C hd four room ⟨0,by omega⟩ w sym even allowed
  refine ⟨t,?_⟩
  intro a b c ab ac bc
  obtain ⟨z,hz,hz',hz'',hr⟩ := read a b c ab ac bc
  refine ⟨z,hz,hz',hz'',?_⟩
  rw [← test a b c ab ac bc]
  omega

end DenseTriangleExtensions
#print axioms DenseTriangleExtensions.paperA_cut_membership
