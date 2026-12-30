module

public import OddCommonMiss
public import OddSmallRowsCount

/-!
# Cost of common missing partners in the small complete-row regime

Each row in X sees at most two low vertices. Restricting their common
misses to an arbitrary set Z therefore costs at most twice the missing
mass of Z. In particular, a high image of a heavy vertex incident with
at least q/2 rows of X belongs to the exceptional high set.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem Xy_high_le (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {y : Fin n} (heavy : 2 ≤ (highMiss G q y).card)
    (present : (Xy G q y).Nonempty) (lowimage : commonMiss G q y ∈ lowSet G q) :
    (highMiss G q y).card ≤ q := by
  obtain ⟨i,hi⟩ := present
  have sub := Xy_high_subset G q free cap hi (common_spec G q free cap heavy hi)
  exact (card_le_card sub).trans ((G.card_neighborFinset_eq_degree _).le.trans
    ((mem_lowSet G q).mp lowimage))

/-- Charge each incident row to a distinct missing pair at the image. -/
theorem Xy_image_weight (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {y : Fin n} (heavy : 2 ≤ (highMiss G q y).card) :
    ((Xy G q y).card:ℤ) ≤ u G (commonMiss G q y) := by
  rw [← mul_one ((Xy G q y).card:ℤ), ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := Xy G q y)
    (fun i => U_nonneg G (commonMiss G q y) i))
  exact sum_le_sum fun i hi => by rw [U_symm,common_spec G q free cap heavy hi]

/-- Multiplicity at most two, valid for any collection of images. -/
theorem image_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {Y Z : Finset (Fin n)} (low : Y ⊆ lowSet G q)
    (heavy : ∀ y ∈ Y, 2 ≤ (highMiss G q y).card)
    (image : ∀ y ∈ Y, commonMiss G q y ∈ Z) :
    (∑ y ∈ Y, ((Xy G q y).card:ℤ)) ≤ 2 * ∑ v ∈ Z, u G v := by
  have each (i) (hi : i ∈ X G q) :
      (hits G Y i : ℤ) ≤ 2 * ∑ v ∈ Z, U G v i := by
    by_cases pos : 0 < hits G Y i
    · obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨hyY,hiy⟩ := mem_filter.mp hy
      have hxy : i ∈ Xy G q y := mem_filter.mpr ⟨hi,hiy.symm⟩
      have h := single_le_sum (f := fun v => U G v i) (fun v _ => U_nonneg G v i)
        (image y hyY)
      rw [U_symm, common_spec G q free cap (heavy y hyY) hxy] at h
      have sub : hits G Y i ≤ hits G (lowSet G q) i :=
        card_le_card (filter_subset_filter _ low)
      have wt := hits_le_weight G q cap i
      have he : sigma G q i = 2 := (X_total G q free hn cap hi).2
      omega
    have nonneg : 0 ≤ ∑ v ∈ Z, U G v i := sum_nonneg fun v _ => U_nonneg G v i
    omega
  change (∑ y ∈ Y, (hits G (X G q) y:ℤ)) ≤ _
  rw [← Nat.cast_sum, transpose_hits, Nat.cast_sum]
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
    sum_le_univ_sum_of_nonneg fun i => U_nonneg G v i) (by decide : (0:ℤ) ≤ 2)

/-- The images outside L cost at most 8B heavy vertices with large X sets. -/
theorem bad_image (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 4 ≤ q) {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    {Y : Finset (Fin n)} (low : Y ⊆ lowSet G q)
    (many : ∀ y ∈ Y, q ≤ 2*(Xy G q y).card)
    (heavy : ∀ y ∈ Y, 2 ≤ (highMiss G q y).card)
    (high : ∀ y ∈ Y, commonMiss G q y ∉ lowSet G q) : Y.card ≤ 8*B := by
  have image (y) (hy : y ∈ Y) : commonMiss G q y ∈ exceptionalHigh G q := by
    have h := Xy_image_weight G q free cap (heavy y hy)
    have size := many y hy
    exact mem_filter.mpr ⟨mem_compl.mpr (high y hy),by omega⟩
  have cost := image_cost G q free hn cap low heavy image
  have mass := (exceptional_budget G q cap).2
  have eq := profile_identity G q free hn cap
  obtain ⟨s,r₀,d,_⟩ := profile_costs G q cap
  have upper : profileE G q ≤ ((completeRows G q).card:ℤ) := by
    linarith only [eq,s,r₀,d,mul_le_mul_of_nonneg_left hw
      (show (0:ℤ) ≤ q+2 by positivity)]
  have lower := sum_le_sum (s := Y) (fun y hy =>
    show (q:ℤ) ≤ 2*((Xy G q y).card:ℤ) by exact_mod_cast many y hy)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at lower
  have bound : (Y.card:ℤ)*q ≤ 8*((completeRows G q).card:ℤ) := by omega
  have count : Y.card*q ≤ 8*(completeRows G q).card := by exact_mod_cast bound
  have total := count.trans (Nat.mul_le_mul_left 8 small)
  rw [← mul_assoc] at total
  exact le_of_mul_le_mul_right total (show 0 < q by omega)

#print axioms Xy_high_le
#print axioms Xy_image_weight
#print axioms image_cost
#print axioms bad_image
end Erdos614.Odd.Small
