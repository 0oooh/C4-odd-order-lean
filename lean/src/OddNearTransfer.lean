module

public import OddIndependent
public import OddSurvivors
public import OddNecessary

/-!
# One-deletion bound when the low set stays below twice q

Let p count low neighbors of complete rows. We give a finite transfer test
with explicit parameters. In particular, if p ≥ q/k and |L| ≤ (2−1/t)q,
the allowed loss of selected vertices is 8(k+1)t. The resulting degree
bound at the next order follows from the proved plane stability theorem.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset Cover
open scoped Classical

variable {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}

/-- Finite test with witness cutoff h and maximum loss K. The bound on
p ensures a center with neighborhood weight strictly less than s. -/
theorem near_transfer_test (free : Sparse G 2) (odd : q%2 = 1)
    (hq : 1000000000000000000000 ≤ q) {s h K : ℕ}
    (small : 33554432*(1+2*K) ≤ q)
    (large : 2*q ≤ s*(P G q).card)
    (room : (lowSet G q).card + 2*h ≤ 2*q)
    (enough : (10000000000000000000 + 3*K)*q ≤ (completeRows G q).card)
    (budget : (2*(q : ℤ)+1)*(s-1 : ℤ) + 5*q+2 < ((K : ℤ)+1)*(h+1)) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  by_contra! high
  obtain ⟨cap,_,_,x,hx,dx,weight,size,_⟩ := necessary free odd (by omega) high
  have hw := (signed_budget G q free rfl high).2.1
  have hs : sigma G q x ≤ (s : ℤ) - 1 := by
    have he : 2*(q : ℤ) ≤ (s : ℤ) * (P G q).card := by exact_mod_cast large
    by_contra! hh
    have h : (s : ℤ) ≤ sigma G q x := by omega
    linarith only [he,weight,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (P G q).card)]
  have sub : selected G q x ⊆ lowSet G q := by
    intro i hi
    exact (mem_lowSet G q).mpr (selected_low G q dx hi)
  have room' : (lowSet G q \ selected G q x).card + 2*h ≤ q := by
    rw [card_sdiff_of_subset sub]
    have h0 : 0 ≤ sigma G q x := sum_nonneg fun i _ => delta_nonneg cap i
    have := card_le_card sub
    omega
  have budget' : (2*(q : ℤ)+1)*sigma G q x + 5*q+2 < ((K : ℤ)+1)*(h+1) := by
    linarith only [budget,mul_le_mul_of_nonneg_left hs
      (show (0:ℤ) ≤ 2*(q : ℤ)+1 by positivity)]
  have rows : (10000000000000000000 + 2*K + K)*q ≤ (completeRows G q).card := by
    rw [show 10000000000000000000 + 2*K + K = 10000000000000000000 + 3*K by omega]
    exact enough
  have pack := selected_packing G q free rfl cap (by omega) hx room' budget' rows
  exact (not_lt_of_ge (transfer_local odd hq small free cap pack)) high

def nearLoss (k t : ℕ) := (4*k+4)*(2*t)

private theorem cutoff_budget {k t : ℕ} (ht : 1 ≤ t) (hq : 2*k+1 ≤ q) :
    (2*(q : ℤ)+1)*((2*k : ℕ)-1 : ℤ) + 5*q+2 <
      ((nearLoss k t : ℤ)+1)*((q/(2*t) : ℕ)+1 : ℤ) := by
  have hdiv : q < 2*t*(q/(2*t)+1) := by
    have := Nat.div_add_mod q (2*t)
    have := Nat.mod_lt q (show 0 < 2*t by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmul : (4*k+4)*q ≤ nearLoss k t * (q/(2*t)+1) := by
    rw [nearLoss, mul_assoc]
    exact Nat.mul_le_mul_left _ hdiv.le
  have hmul' : (4*(k : ℤ)+4)*q ≤ (nearLoss k t : ℤ)*((q/(2*t) : ℕ)+1 : ℤ) := by
    exact_mod_cast hmul
  have hq' : 2*(k : ℤ)+1 ≤ q := by exact_mod_cast hq
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hmul',hq',Int.natCast_nonneg (q/(2*t))]

/-- The density parameters k and t are independent. Setting t = k gives
the criterion with p ≥ q/k and |L| ≤ (2−1/k)q. -/
theorem near_transfer (free : Sparse G 2) (odd : q%2 = 1)
    {k t : ℕ} (ht : 1 ≤ t)
    (hq : 1000000000000000000000 ≤ q)
    (small : 33554432*(1+2*nearLoss k t) ≤ q)
    (large : q ≤ k*(P G q).card)
    (few : t*(lowSet G q).card + q ≤ 2*t*q)
    (enough : (10000000000000000000+3*nearLoss k t)*q ≤ (completeRows G q).card) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  have hkq : 2*k+1 ≤ q := by
    have h : 4*k+4 ≤ nearLoss k t := by
      unfold nearLoss
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine near_transfer_test free odd hq small
    (s := 2*k) (h := q/(2*t)) ?_ ?_ enough (cutoff_budget ht hkq)
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ large
  · apply le_of_mul_le_mul_left _ ht
    have hd := Nat.div_add_mod q (2*t)
    linarith only [few,hd,Nat.zero_le (q % (2*t))]

/-- Single-parameter statement with all thresholds expanded. -/
theorem near_transfer_k (free : Sparse G 2) (odd : q%2 = 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hq : max 1000000000000000000000 (33554432*(1+16*k*(k+1))) ≤ q)
    (large : q ≤ k*(P G q).card)
    (few : k*(lowSet G q).card + q ≤ 2*k*q)
    (enough : (10000000000000000000+24*k*(k+1))*q ≤ (completeRows G q).card) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  refine near_transfer free odd hk (le_of_max_le_left hq) ?_ large few ?_
  · rw [show 2*nearLoss k k = 16*k*(k+1) by unfold nearLoss; ring]
    exact le_of_max_le_right hq
  · rw [show 3*nearLoss k k = 24*k*(k+1) by unfold nearLoss; ring]
    exact enough

#print axioms near_transfer_test
#print axioms near_transfer
#print axioms near_transfer_k

end Erdos614.Odd
