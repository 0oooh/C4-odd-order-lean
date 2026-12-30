module

public import OddSmallCoverage

/-!
# From complete-row coverage to a positive density of heavy vertices

Equations (9) and (10) force many heavy vertices of deficiency one
unless the deficiency-two count is already large enough to invoke
the first-profile argument.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Even the largest individual deficiency is negligible at the chosen cutoff. -/
theorem small_delta (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q) (i : Fin n) :
    10^24 * delta G q i ≤ (q:ℤ) := by
  have cost := (coverage_costs G q free hn cap hw).1
  have nn := (profile_costs G q cap).2.2.2
  have sq := profile_square G q cap i
  zify at hq small
  have bound : (10^24 * delta G q i)^2 ≤ (q:ℤ)^2 := by
    linarith only [cost,nn,sq,hq,small,mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg q)]
  by_contra! big
  have h := mul_self_lt_mul_self (Int.natCast_nonneg q) big
  linarith only [h,bound]

/-- The same bound applies to all exceptional images, whether high or low. -/
theorem small_u (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q) (i : Fin n) :
    10^24 * u G i ≤ 2*(q:ℤ)^2 := by
  have weight : (∑ j ∈ G.neighborFinset i, delta G q j) ≤ W G q := by
    rw [← sum_delta]
    exact sum_le_univ_sum_of_nonneg fun j => delta_nonneg cap j
  have d := small_delta G q free hn cap hw hq small i
  rw [row G q free (by simpa [pow_two] using hn)]
  zify at hq
  linarith only [weight,hw,mul_le_mul_of_nonneg_left d (Int.natCast_nonneg q),
    mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg q),Int.natCast_nonneg q]

theorem absent_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q) :
    5000 * (∑ i ∈ absent G q, u G i) ≤ (q:ℤ)^2 := by
  have cnt : (absent G q).card ≤ 8*(11*10^18) :=
    few_half G q free hn cap hw small (filter_subset _ _) (fun _ hi => by
      rw [(mem_filter.mp hi).2]
      omega)
  have sum := sum_le_sum (s := absent G q) fun i _ => small_u G q free hn cap hw hq small i
  rw [← mul_sum,sum_const,nsmul_eq_mul] at sum
  zify at cnt
  linarith only [sum,mul_le_mul_of_nonneg_right cnt (sq_nonneg (q:ℤ)),sq_nonneg (q:ℤ)]

/-- Equation (10) with a uniform error of at most q²/1000 in coverage. -/
theorem coverage_bound (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q) :
    1000*(Plane.NC G q).card ≤ 1000*((heavyOnes G q).card+(twos G q).card)*q + q^2 := by
  have main := coverage_raw G q free hn cap hw
  have err := absent_cost G q free hn cap hw hq small
  zify at hq small ⊢
  linarith only [main,err,small,mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg q),
    Int.natCast_nonneg q]

/-- Each deficiency-two vertex contributes one unit of excess. -/
theorem twos_le_profile :
    ((twos G q).card:ℤ) ≤ profileS G q := by
  have each (i) (hi : i ∈ lowSet G q) :
      (if delta G q i = 2 then (1:ℤ) else 0) ≤ delta G q i - 1 := by
    have := low_delta G q hi
    split <;> omega
  have h := sum_le_sum each
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

/-- Equation (9) specialized to an arbitrary rational lower bound for |C|/q. -/
theorem coverage_lower (free : Sparse G 2) (positive : 0 < q)
    {a b : ℕ} (many : a*q ≤ b*(completeRows G q).card) :
    a*q^2 ≤ (a+b)*(Plane.NC G q).card := by
  have full := Plane.full_neighborhood G q free (completeRows G q)
    (fun _ hi => (mem_completeRows_iff.mp hi).1)
  change (q+1)^2 * (completeRows G q).card ≤
    (Plane.NC G q).card * (q+(completeRows G q).card) at full
  have weak := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show q ≤ q+1 by omega) 2)).trans full
  apply le_of_mul_le_mul_right _ (show 0 < q+(completeRows G q).card by omega)
  linarith only [Nat.mul_le_mul_left (q^2) many,Nat.mul_le_mul_left (a+b) weak]

theorem many_heavy (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (lower : (q:ℤ)+3+3*profileS G q ≤ (completeRows G q).card)
    (few : 3*(twos G q).card ≤ 2*q) :
    q ≤ 100*(heavyOnes G q).card := by
  have pos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hi := coverage_bound G q free hn cap hw hq small
  have enough : q + 3*(twos G q).card ≤ (completeRows G q).card := by
    have := twos_le_profile G q
    omega
  by_contra! tiny
  have half := coverage_lower G q free pos (a := 1) (b := 1) (by omega)
  have twos : 48*q ≤ 100*(twos G q).card := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [hi,half,Nat.mul_le_mul_right q tiny.le,Nat.zero_le (q^2)]
  have stronger := coverage_lower G q free pos (a := 12) (b := 5) (by omega)
  linarith only [hi,stronger,Nat.mul_le_mul_right q tiny.le,
    Nat.mul_le_mul_right q few,pow_pos pos 2]

#print axioms small_delta
#print axioms small_u
#print axioms absent_cost
#print axioms coverage_bound
#print axioms twos_le_profile
#print axioms coverage_lower
#print axioms many_heavy

end Erdos614.Odd.Small
