import ThreeBlockReserveGroupSample
import ThreeBlockReservePairRealization

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

variable {V C L : Type*} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}

theorem reserve_cell_card (z : C) :
    (reserveCellVertices cell z).card = Fintype.card (ReserveFibre cell z) := by
  rw [Fintype.card_subtype]
  rfl

theorem reserve_filter_classical {W : Type*} (S : Finset W) (P : W → Prop) (d : DecidablePred P) :
    @Finset.filter W P d S = @Finset.filter W P (fun w => Classical.propDecidable (P w)) S := by
  ext w
  simp only [mem_filter]

namespace ReserveGroupLedger

variable (G : ReserveGroupLedger cell pairs L)

theorem raw_fibre (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
    G.raw fallback sample r.1 c.1 =
      ((G.pair p).raw (G.seed fallback sample p) r c).map Subtype.val := by
  unfold raw ReservePairLedger.raw seed
  by_cases h : (G.pair p).live r c <;> simp [G.live_fibre p r c,h]

theorem raw_symm (fallback : L) (sample : ∀ e, G.edgeLabels fallback e) (u v : V) :
    G.raw fallback sample u v = G.raw fallback sample v u := by
  unfold raw
  classical
  have h : s(u,v) = s(v,u) := Sym2.eq_swap
  rw [← h]
  by_cases he : G.live u v
  · simp [he,(G.live_symm u v).mp he]
  · have hv : ¬ G.live v u := mt (G.live_symm u v).mpr he
    simp [he,hv]

/-- Restrict a physical test to the fibre of its candidate cell. -/
theorem windows_on_fibre (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    {k n : ℕ} {ε : ℝ} (hWin : G.Windows fallback sample k n ε)
    (z : C) (S : Finset V) (kind : V → L) (hS : S.card ≤ k)
    (hSep : ∀ r ∈ S, cell r ≠ z) (hAllowed : G.AdmitsQuery fallback z S kind) :
    |(((univ : Finset (ReserveFibre cell z)).filter (fun v =>
        ∀ r ∈ S, G.raw fallback sample r v.1 = some (kind r))).card : ℝ) -
      ∑ v ∈ (univ : Finset (ReserveFibre cell z)).filter (fun v => ∀ r ∈ S, G.live r v.1),
        ∏ r ∈ S, (G.rateOn fallback s(r,v.1) (kind r) : ℝ)| ≤ ε*n := by
  have himage (P : V → Prop) [DecidablePred P] :
      ((univ : Finset (ReserveFibre cell z)).filter (fun v => P v.1)).image Subtype.val =
        (reserveCellVertices cell z).filter P := by
    ext v
    constructor
    · intro h
      obtain ⟨⟨v',hv'⟩,hP,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨by simp [reserveCellVertices,hv'],(mem_filter.mp hP).2⟩
    · intro h
      have hv := (mem_filter.mp (mem_filter.mp h).1).2
      refine mem_image.mpr ⟨⟨v,hv⟩,?_,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have h := hWin z S kind hS hSep hAllowed
  unfold reserveQueryMatches liveCandidates at h
  rw [← himage,← himage,card_image_of_injective _ Subtype.val_injective,
    sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h

private theorem row_count_card {X Y A : Type*} [Fintype Y] (B : X → Y → Option A)
    (r : X) (l : A) :
    reserveRowCount B r l = (↑(univ.filter (fun c => B r c = some l)).card : ℤ) := by
  unfold reserveRowCount reserveLabelScore
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro c _
  split_ifs <;> simp

private theorem map_val_some {K : Finset L} {a : Option K} (l : K) :
    a.map Subtype.val = some l.1 ↔ a = some l := by
  cases a with
  | none => simp
  | some v =>
    simp only [Option.map_some,Option.some.injEq]
    exact Subtype.ext_iff.symm

/-- The singleton test on the opposite cell is the row count. This
helper also applies to the column count with the endpoints reversed. -/
private theorem singleton_window (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    {k n : ℕ} {ε : ℝ} (hWin : G.Windows fallback sample k n ε) (hk : 1 ≤ k)
    (z : C) (r : V) (l : L) (hSep : cell r ≠ z)
    (raw : ReserveFibre cell z → Option L) (available : ReserveFibre cell z → Prop)
    (ν : ℝ≥0) (hLabel : ∀ v : ReserveFibre cell z, l ∈ G.edgeLabels fallback s(r,v.1))
    (hRaw : ∀ v : ReserveFibre cell z, G.raw fallback sample r v.1 = raw v)
    (hLive : ∀ v : ReserveFibre cell z, G.live r v.1 ↔ available v)
    (hRate : ∀ v : ReserveFibre cell z, G.rateOn fallback s(r,v.1) l = ν) :
    |(((univ : Finset (ReserveFibre cell z)).filter (fun v => raw v = some l)).card : ℝ) -
      (ν : ℝ)*(univ.filter available).card| ≤ ε*n := by
  have hAdmits : G.AdmitsQuery fallback z {r} (fun _ => l) := by
    intro u hu v hv
    have hz : cell v = z := (mem_filter.mp (mem_filter.mp hv).1).2
    rw [mem_singleton.mp hu]
    exact hLabel ⟨v,hz⟩
  have h := G.windows_on_fibre fallback sample hWin z {r} (fun _ => l) (by simpa)
    (by simpa using hSep) hAdmits
  simp only [mem_singleton,forall_eq,prod_singleton,hRaw,hLive,hRate] at h
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using h

/-- Every local row, column, and witness window is a member of the
single physical sample. -/
theorem pair_windows [Fintype L] (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    {k n : ℕ} {ε : ℝ} (hWin : G.Windows fallback sample k n ε)
    (hL : Fintype.card L ≤ k) (hk : 1 ≤ k) (p : pairs) :
    ReservePairWindows (G.pair p) (G.seed fallback sample p) n ε := by
  let D := G.pair p
  let seed := G.seed fallback sample p
  have ho := G.ordered p.1 p.2
  have hFlip (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
      pairOf cell s(c.1,r.1) = p.1 := by rw [Sym2.eq_swap,G.pairOf_fibre p r c]
  constructor
  · intro r l
    have h := G.singleton_window fallback sample hWin hk p.1.2 r.1 l.1
      (by rw [r.2]; exact ho.ne) (fun c => (D.raw seed r c).map Subtype.val) (D.live r)
      (D.rate l)
      (fun c => by rw [G.edgeLabels_pair fallback p (G.pairOf_fibre p r c)]; exact l.2)
      (G.raw_fibre fallback sample p r) (G.live_fibre p r)
      (fun c => G.rateOn_pair fallback p (G.pairOf_fibre p r c) l)
    change |(reserveRowCount (D.raw seed) r l : ℝ) - _| ≤ _
    rw [row_count_card,Int.cast_natCast]
    simpa only [map_val_some,D,reserve_filter_classical] using h
  · intro c l
    have h := G.singleton_window fallback sample hWin hk p.1.1 c.1 l.1
      (by rw [c.2]; exact ho.ne.symm) (fun r => (D.raw seed r c).map Subtype.val) (fun r => D.live r c)
      (D.rate l)
      (fun r => by rw [G.edgeLabels_pair fallback p (hFlip r c)]; exact l.2)
      (fun r => (G.raw_symm fallback sample c.1 r.1).trans (G.raw_fibre fallback sample p r c))
      (fun r => (G.live_symm _ _).trans (G.live_fibre p r c))
      (fun r => G.rateOn_pair fallback p (hFlip r c) l)
    change |(reserveRowCount (fun c r => D.raw seed r c) c l : ℝ) - _| ≤ _
    rw [row_count_card,Int.cast_natCast]
    simpa only [map_val_some,D,reserve_filter_classical] using h
  · intro S kind _ hS
    let I := S.image Subtype.val
    let req (r : V) := if h : cell r = p.1.1 then (kind ⟨r,h⟩).1 else fallback
    have hIc : I.card ≤ k := by
      rw [card_image_of_injective _ Subtype.val_injective]
      exact hS.trans ((card_le_univ D.labels).trans hL)
    have hReq (r : ReserveFibre cell p.1.1) : req r.1 = (kind r).1 := by simp [req,r.2]
    have hSep (r : V) (hr : r ∈ I) : cell r ≠ p.1.2 := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hr
      rw [u.2]
      exact ho.ne
    have hAllowed : G.AdmitsQuery fallback p.1.2 I req := by
      intro r hr v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hr
      let c : ReserveFibre cell p.1.2 := ⟨v,(mem_filter.mp (mem_filter.mp hv).1).2⟩
      change req u.1 ∈ G.edgeLabels fallback s(u.1,c.1)
      rw [hReq,G.edgeLabels_pair fallback p (G.pairOf_fibre p u c)]
      exact (kind u).2
    have h := G.windows_on_fibre fallback sample hWin p.1.2 I req hIc hSep hAllowed
    have hForall (P : V → Prop) : (∀ r ∈ I, P r) ↔ ∀ r ∈ S, P r.1 := by
      constructor
      · intro h r hr
        exact h _ (mem_image_of_mem _ hr)
      · intro h r hr
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
        exact h u hu
    simp only [hForall,G.raw_fibre fallback sample p,hReq,map_val_some,G.live_fibre p] at h
    simp_rw [show ∀ c : ReserveFibre cell p.1.2,
        (∏ r ∈ I, (G.rateOn fallback s(r,c.1) (req r) : ℝ)) =
          ∏ r ∈ S, (D.rate (kind r) : ℝ) from by
      intro c
      rw [prod_image (fun _ _ _ _ he => Subtype.ext he)]
      apply prod_congr rfl
      intro r _
      rw [hReq,G.rateOn_pair fallback p (G.pairOf_fibre p r c) (kind r)]] at h
    simpa only [reserveWitnessColumns,D,reserve_filter_classical] using h

end ReserveGroupLedger

#print axioms ReserveGroupLedger.windows_on_fibre
#print axioms ReserveGroupLedger.pair_windows

end

end DLP.PaperC
