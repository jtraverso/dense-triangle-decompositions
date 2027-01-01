module

public import DLP.IntegralAudit.ParityLedger

@[expose] public section

namespace DLP.IntegralAudit
open Finset

def bankCarry (s : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => carry (s i) (bankCarry s i)

theorem bankCarry_prefix (s : ℕ → Bool) (i : ℕ) :
    bit (bankCarry s i) = (1+i+∑ j ∈ range i, bit (s j)) % 2 := by
  induction i with
  | zero => simp [bankCarry,bit]
  | succ i ih =>
    rw [bankCarry,carry_bit,ih,sum_range_succ]
    omega

theorem bankCarry_end (s : ℕ → Bool) (r : ℕ) (hodd : (r+1) % 2 = 1)
    (heven : (∑ i ∈ range (r+1), bit (s i)) % 2 = 0) : bankCarry s (r+1) = false := by
  have hz : (1+(r+1)+∑ i ∈ range (r+1), bit (s i)) % 2 = 0 := by omega
  have h := (bankCarry_prefix s (r+1)).trans hz
  cases hx : bankCarry s (r+1) <;> simp [hx,bit] at h ⊢

/-- Number of cells in R14 §7. Pay the dummy terminal when the
complement has odd parity, then pad the chain to odd length. -/
def bankLength (m h : ℕ) : ℕ :=
  let t := m + (m-h)%2
  t + (1-t%2)

/-- Unselected terminals, together with the optional dummy terminal. -/
def bankRequests (m h : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (range m \ Q) ∪ if (m-h)%2 = 1 then {m} else ∅

/-- A selector with the prescribed parity leaves an even number of
bank requests. Both the dummy terminal and the number of cells are
fixed before the selector is chosen. -/
theorem bank_request_parity (m h : ℕ) (hh : h ≤ m) (Q : Finset ℕ) (hQ : Q ⊆ range m)
    (hpar : Q.card % 2 = h % 2) :
    bankLength m h % 2 = 1 ∧ bankRequests m h Q ⊆ range (bankLength m h) ∧
      (∑ i ∈ range (bankLength m h), bit (decide (i ∈ bankRequests m h Q))) % 2 = 0 := by
  have hlength : m + (m-h)%2 ≤ bankLength m h := by dsimp [bankLength]; omega
  have hodd : bankLength m h % 2 = 1 := by dsimp [bankLength]; omega
  have hsub : bankRequests m h Q ⊆ range (bankLength m h) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_range.mpr ((mem_range.mp (mem_sdiff.mp hi).1).trans_le (by omega))
    · by_cases hd : (m-h)%2 = 1
      · rw [ite_eq_left hd,mem_singleton] at hi
        exact mem_range.mpr (by omega)
      · simp [hd] at hi
  have hc : (bankRequests m h Q).card = m-Q.card+(m-h)%2 := by
    unfold bankRequests
    have hr : (range m \ Q).card = m - Q.card := by rw [card_sdiff_of_subset hQ,card_range]
    by_cases hd : (m-h)%2 = 1
    · rw [ite_eq_left hd,card_union_of_disjoint,hr,card_singleton,hd]
      exact disjoint_singleton_right.mpr (fun hm => (Nat.lt_irrefl m) (mem_range.mp (mem_sdiff.mp hm).1))
    · have hd' : (m-h)%2 = 0 := by omega
      rw [ite_eq_right hd,union_empty,hr,hd',add_zero]
  have hs : (∑ i ∈ range (bankLength m h), bit (decide (i ∈ bankRequests m h Q))) = (bankRequests m h Q).card := by
    simp only [bit,decide_eq_true_eq]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
    simp
  have hcard := (card_le_card hQ).trans_eq (card_range m)
  exact ⟨hodd,hsub,by rw [hs,hc]; omega⟩

set_option maxHeartbeats 1100000 in
/-- Assemble an odd chain of installed bank cells. Each installed
cell supplies a local decomposition for its zero or two requested
roots. The global load contains every interface once, and only the
requested terminals. The absent boundary interfaces are never requested. -/
theorem bank_chain_load {E T : Type*} [Fintype T]
    (c : E → T → ℕ) (r : ℕ) (p u v : ℕ → E → ℕ) (s : ℕ → Bool)
    (hodd : (r+1) % 2 = 1) (heven : (∑ i ∈ range (r+1), bit (s i)) % 2 = 0)
    (hcell : ∀ i ∈ range (r+1), ∀ b d : Bool, (i = 0 → b = false) → (i = r → d = false) →
      (bit (s i) + bit b + bit d = 0 ∨ bit (s i) + bit b + bit d = 2) →
      ∃ f : T → ℕ, load c f = p i + take (s i) (u i) + take b (v i) + take d (v (i+1))) :
    ∃ f : T → ℕ, load c f =
      (∑ i ∈ range (r+1), p i) + (∑ i ∈ range r, v (i+1)) + (∑ i ∈ range (r+1), take (s i) (u i)) := by
  classical
  let x := bankCarry s
  have hx : x (r+1) = false := bankCarry_end s r hodd heven
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) : ∃ f : T → ℕ,
      load c f = p i + take (s i) (u i) + take (!(x i)) (v i) + take (x (i+1)) (v (i+1)) :=
    hcell i hi _ _ (fun h => h.symm ▸ rfl) (fun h => h.symm ▸ hx) (even_cell (s i) (x i))
  choose g hg using hloc
  let f (i : ℕ) : T → ℕ := if hi : i ∈ range (r+1) then g i hi else 0
  refine ⟨∑ i ∈ range (r+1), f i,?_⟩
  rw [load_sum]
  calc
    _ = ∑ i ∈ range (r+1),
        (p i + take (s i) (u i) + (take (!(x i)) (v i) + take (x (i+1)) (v (i+1)))) := by
      apply sum_congr rfl
      intro i hi
      rw [show f i = g i hi from dite_eq_left hi,hg]
      ac_rfl
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,chain_interfaces_closed v x r rfl hx]
      ac_rfl

/-- Use the installed bank cells for the complement of a catalogue
selection, including the dummy terminal prescribed by R14 §7. -/
theorem bank_load_for_catalogue_selection {E T : Type*} [Fintype T]
    (c : E → T → ℕ) (m h : ℕ) (hh : h ≤ m) (Q : Finset ℕ)
    (hQ : Q ⊆ range m) (hpar : Q.card % 2 = h % 2)
    (p u v : ℕ → E → ℕ)
    (hcell : ∀ i ∈ range (bankLength m h), ∀ b d : Bool,
      (i = 0 → b = false) → (i + 1 = bankLength m h → d = false) →
      (bit (decide (i ∈ bankRequests m h Q)) + bit b + bit d = 0 ∨
        bit (decide (i ∈ bankRequests m h Q)) + bit b + bit d = 2) →
      ∃ f : T → ℕ, load c f = p i + take (decide (i ∈ bankRequests m h Q)) (u i) +
        take b (v i) + take d (v (i+1))) :
    ∃ f : T → ℕ, load c f = (∑ i ∈ range (bankLength m h), p i) +
      (∑ i ∈ range (bankLength m h - 1), v (i+1)) +
      (∑ i ∈ range (bankLength m h), take (decide (i ∈ bankRequests m h Q)) (u i)) := by
  obtain ⟨hodd,_,heven⟩ := bank_request_parity m h hh Q hQ hpar
  let r := bankLength m h - 1
  have hr : r+1 = bankLength m h := by dsimp [r]; omega
  have hcell' (i : ℕ) (hi : i ∈ range (r+1)) (b d : Bool)
      (hb : i = 0 → b = false) (hd : i = r → d = false)
      (hs : bit (decide (i ∈ bankRequests m h Q)) + bit b + bit d = 0 ∨
        bit (decide (i ∈ bankRequests m h Q)) + bit b + bit d = 2) :=
    hcell i (hr ▸ hi) b d hb (fun h => hd (by omega)) hs
  simpa only [hr] using bank_chain_load c r p u v (fun i => decide (i ∈ bankRequests m h Q))
    (by rwa [hr]) (by rwa [hr]) hcell'

end DLP.IntegralAudit

#print axioms DLP.IntegralAudit.bankCarry_prefix
#print axioms DLP.IntegralAudit.bankCarry_end
#print axioms DLP.IntegralAudit.bank_request_parity
#print axioms DLP.IntegralAudit.bank_chain_load
#print axioms DLP.IntegralAudit.bank_load_for_catalogue_selection
