module
public import OddRectangleCost

/-!
# No large zero rectangle across high and low vertices

A loss of at most 5 q h high vertices and 4 h low vertices still
leaves a missing pair when h is the integer part of q / 10^9.
-/
@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

private theorem square_room {q h m : ℕ} (hq : 10^12 ≤ q)
    (cut : 10^9*h ≤ q) (size : (10^12+1)*m ≤ q^2+q) :
    2*q ≤ (q/10000+1)^2 ∧ 5*q*h+m ≤ (q/10000+1)^2 := by
  have h1 : q < 10000 * (q/10000+1) := by omega
  have hs := Nat.pow_le_pow_left h1.le 2
  have h2 : 10^12*q ≤ q^2 := by simpa [sq, mul_comm] using Nat.mul_le_mul_left q hq
  constructor
  · linarith only [hs,h2,Nat.zero_le q]
  · linarith only [hs,h2,Nat.mul_le_mul_left q cut,size,Nat.zero_le m,Nat.zero_le q]

private theorem impossible_cost {q r j l t h : ℕ}
    (hq : 10^12 ≤ q) (hr : r = q/10000+1) (cut : 10^9*h ≤ q)
    (size : q ≤ 1000*j) (far : 10^5*(2*q-l) ≤ q) (length : q ≤ t+4*h)
    (cost : ((q:ℤ)-1)*j ≤ (q:ℤ)*(q-(t:ℤ)) + (4*(q:ℤ)+2)*(2*(q:ℤ)-l)
      + 6*(q:ℤ)*r + 5*q) : False := by
  have h1 : 10000*(r:ℤ) ≤ (q:ℤ)+10000 := by omega
  have h2 : (10:ℤ)^5*(2*(q:ℤ)-l) ≤ q := by omega
  have h3 : (10:ℤ)^9*((q:ℤ)-t) ≤ 4*q := by omega
  have h4 : (q:ℤ) ≤ 1000*(j:ℤ) := by omega
  have h5 : (10:ℤ)^12 ≤ (q:ℤ) := by omega
  have q0 := Int.natCast_nonneg q
  linarith only [cost,mul_le_mul_of_nonneg_left h1 q0,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(q:ℤ)+2 by positivity),
    mul_le_mul_of_nonneg_left h3 q0,
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ (q:ℤ)-1 by omega),
    mul_le_mul_of_nonneg_left h5 q0,h5]

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem rectangle_nonzero (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (hq : 10^12 ≤ q) (many : 10^12*q ≤ (completeRows G q).card)
    (far : 10^5*(2*q-(lowSet G q).card) ≤ q)
    {V J T : Finset (Fin n)} (high : V ⊆ (lowSet G q)ᶜ)
    (low : J ∪ T ⊆ lowSet G q) (disj : Disjoint J T)
    (size : q ≤ 1000*J.card) (light : ∀ i ∈ J, (highMiss G q i).card ≤ 1)
    {h : ℕ} (cut : 10^9*h ≤ q)
    (height : (lowSet G q)ᶜ.card ≤ V.card + 5*q*h)
    (length : q ≤ T.card + 4*h) :
    ∃ v ∈ V, ∃ w ∈ T, U G v w ≠ 0 := by
  by_contra! rect
  have waste := full_uncovered G q free hn (by omega) many
  obtain ⟨l1,l2⟩ := square_room hq cut (waste.trans_eq hn)
  have room : ((lowSet G q)ᶜ \ (V ∩ Plane.NC G q)).card ≤ (q/10000+1)^2 := by
    have sub : (lowSet G q)ᶜ \ (V ∩ Plane.NC G q) ⊆
        ((lowSet G q)ᶜ \ V) ∪ (Plane.NC G q)ᶜ := by
      intro i hi
      obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
      by_cases hy : i ∈ V
      · exact mem_union_right _ (mem_compl.mpr fun hx => hv (mem_inter.mpr ⟨hy,hx⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hy⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset high]
    omega
  have ls : (lowSet G q).card ≤ 2*q := by
    have h := sum_le_sum (s := lowSet G q) fun i hi => low_delta G q hi
    rw [sum_low_delta G q cap,sum_const,nsmul_eq_mul,mul_one] at h
    omega
  have c := rectangle_cost G q free hn cap hw high low disj light rect (ls.trans l1) room
  exact impossible_cost hq rfl cut size far length c

#print axioms rectangle_nonzero
end Erdos614.Odd.Cover
