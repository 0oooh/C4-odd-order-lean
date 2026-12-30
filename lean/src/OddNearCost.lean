module
public import OddSingleMiss

/-!
# A uniform loss bound when the low set is separated from size 2q

Let p = |P|, m = min σ on P, a = 2q − |L|, c = |S ∖ survivors|,
and z count vertices of deficiency two adjacent to P. The row estimates
control a z. Summing σ over disjoint neighborhoods gives a lower bound
p m. Combining the two forces bounded m even if p is sublinear in q.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

def nearCost (t : ℕ) := 2*t*(40+48*t)
def nearThreshold (t : ℕ) := 12*t*(5+8*t)

theorem threshold_cost (t : ℕ) : nearThreshold t ≤ nearCost t := by
  unfold nearThreshold nearCost
  nlinarith

theorem near_floor {t q : ℕ} (ht : 1 ≤ t) :
    q < (2*t)*(q/(2*t)+1) := by
  have := Nat.div_add_mod q (2*t)
  have := Nat.mod_lt q (show 0 < 2*t by omega)
  rw [mul_add, mul_one]
  omega

private theorem absorb {t p m c z : ℤ} (ht : 1 ≤ t) (hm : 0 ≤ m)
    (hp : 12*t*(5+8*t) ≤ p) (hc : c ≤ 2*t*(3*m+7))
    (hz : z ≤ t*(3*m+7+4*(p+c))) (hs : p*m ≤ 4*(p+c)+2*z) :
    m ≤ 11+16*t := by
  let F := 4+8*t
  let D := 2*t*(5+8*t)
  have hd : 6*D ≤ p := by unfold D; linarith only [hp]
  have big : 0 < p := by
    have hpos : 0 < D := by unfold D; positivity
    omega
  have main : p*m ≤ F*p + D*(3*m+7) := by
    have e := mul_le_mul_of_nonneg_left hc (show 0 ≤ F from by unfold F; positivity)
    unfold D F at *
    linarith only [hs,hz,e]
  have keep := mul_le_mul_of_nonneg_right hd (show 0 ≤ 3*m+7 by omega)
  apply le_of_mul_le_mul_left _ big
  unfold F at main
  linarith only [keep, main, big]

/-- The hypotheses correspond to survivor loss, exceptional rows, and
the total neighborhood weight of P. -/
theorem bounded_sigma {t q p c z : ℕ} {m a : ℤ}
    (ht : 1 ≤ t) (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hp : nearThreshold t ≤ p) (ha : (q : ℤ) ≤ t*a)
    (hc : (c : ℤ)*((q/(2*t) : ℕ)+1 : ℤ) ≤ (2*(q:ℤ)+1)*m + 5*q+2)
    (hz : a*z ≤ (2*(q:ℤ)+1)*m + 5*q+2 + q*(4*((p:ℤ)+c)))
    (hs : (p:ℤ)*m ≤ 4*((p:ℤ)+c)+2*z) :
    (2*(q:ℤ)+1)*m + 5*q+2 < ((nearCost t:ℤ)+1)*((q/(2*t) : ℕ)+1 : ℤ) := by
  have q1 : 1 ≤ (q:ℤ) := by exact_mod_cast hq
  have tt : 1 ≤ (t:ℤ) := by exact_mod_cast ht
  have floor : (q:ℤ) < (2*(t:ℤ))*((q/(2*t) : ℕ)+1 : ℤ) := by
    exact_mod_cast near_floor (q := q) ht
  have budget : (2*(q:ℤ)+1)*m + 5*q+2 ≤ q*(3*m+7) := by
    linarith only [q1,mul_le_mul_of_nonneg_right q1 hm]
  have drop : (c:ℤ) ≤ 2*(t:ℤ)*(3*m+7) := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < ((q/(2*t) : ℕ)+1 : ℤ) by positivity)
    linarith only [hc,budget,mul_le_mul_of_nonneg_right floor.le (show 0 ≤ 3*m+7 by omega)]
  have mass : (z:ℤ) ≤ (t:ℤ)*(3*m+7+4*((p:ℤ)+c)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by omega)
    have h1 := mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg z)
    have h2 := mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg t)
    have h3 := mul_le_mul_of_nonneg_left budget (Int.natCast_nonneg t)
    linarith only [h1,h2,h3]
  have large : 12*(t:ℤ)*(5+8*t) ≤ p := by unfold nearThreshold at hp; exact_mod_cast hp
  have h := absorb tt hm large drop mass hs
  have b := mul_le_mul_of_nonneg_left (show 3*m+7 ≤ 40+48*(t:ℤ) by omega) (Int.natCast_nonneg q)
  have e := mul_lt_mul_of_pos_right floor (show 0 < 40+48*(t:ℤ) by omega)
  unfold nearCost
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linarith only [budget,b,e,Int.natCast_nonneg (q/(2*t))]

#print axioms threshold_cost
#print axioms near_floor
#print axioms bounded_sigma
end Erdos614.Odd.Cover
