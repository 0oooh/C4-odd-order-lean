module

public import Mathlib

/-!
# Rank of columns with pairwise intersections of size at most one

Sum the row equations over the union of the supports of the positive
columns. A positive coefficient occurs at least h times. Each negative
coefficient occurs at most once for each positive column. Applying the
same argument with the signs reversed proves injectivity for fewer
than 2h columns.
-/

public section
namespace Erdos614.ColumnRank
open Finset

variable {ι ρ : Type*} [DecidableEq ρ] [Fintype ρ]
  {T : Finset ι} {S : ι → Finset ρ} {h : ℕ} {x : ι → ℝ}

/-- Bound the total positive coefficient by its possible cancellations
and the absolute row totals. Each row contributes at most once. -/
theorem positive_bound
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hsize : ∀ i ∈ T, h ≤ (S i).card)
    {b : ρ → ℝ} (hb : ∀ r, ∑ i ∈ T with r ∈ S i, x i = b r) :
    (h : ℝ) * (∑ i ∈ T with 0 < x i, x i) ≤
      ((T.filter fun i => 0 < x i).card : ℝ) * (∑ i ∈ T with x i < 0, -x i) +
      ∑ r, |b r| := by
  let P := T.filter fun i => 0 < x i
  let U := P.biUnion S
  have rows : ∑ r ∈ U, b r = ∑ i ∈ T, ((U ∩ S i).card : ℝ) * x i := by
    simp_rw [← hb, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : U.filter (fun r => r ∈ S i) = U ∩ S i := by ext; simp
    rw [he]
  have neg (i : ι) (hi : i ∈ T) (hx : x i < 0) : (U ∩ S i).card ≤ P.card := by
    rw [show U = P.biUnion S from rfl, biUnion_inter]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ P, 1 := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hjt,hxj⟩ := mem_filter.mp hj
        exact hover j hjt i hi (fun e => by subst j; exact (not_lt_of_ge hx.le) hxj)
      _ = _ := by simp
  rw [← sub_le_iff_le_add']
  calc
    _ ≤ ∑ r ∈ U, b r := by
      rw [rows, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro i hi
      rcases lt_trichotomy (x i) 0 with hx | hx | hx
      · have hc : ((U ∩ S i).card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast neg i hi hx
        simp only [ite_eq_right (not_lt_of_ge hx.le), ite_eq_left hx, mul_zero,
          zero_sub, mul_neg, neg_neg]
        exact mul_le_mul_of_nonpos_right hc hx.le
      · simp [hx]
      · have sub : S i ⊆ U := fun _ hr => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,hr⟩
        have hc : (h : ℝ) ≤ ((U ∩ S i).card : ℝ) := by
          rw [inter_eq_right.mpr sub]
          exact_mod_cast hsize i hi
        simp only [ite_eq_left hx, ite_eq_right (not_lt_of_ge hx.le), mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right hc hx.le
    _ ≤ ∑ r ∈ U, |b r| := sum_le_sum fun r _ => le_abs_self _
    _ ≤ ∑ r, |b r| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

/-- A quantitative rank estimate in terms of the sum of absolute row totals. -/
theorem l1_bound
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hsize : ∀ i ∈ T, h ≤ (S i).card)
    {b : ρ → ℝ} (hb : ∀ r, ∑ i ∈ T with r ∈ S i, x i = b r) :
    (2 * (h : ℝ) - T.card) * (∑ i ∈ T, |x i|) ≤ 4 * ∑ r, |b r| := by
  classical
  let P := T.filter fun i => 0 < x i
  let N := T.filter fun i => x i < 0
  let a := ∑ i ∈ P, x i
  let c := ∑ i ∈ N, -x i
  let y := ∑ r, |b r|
  have ha : 0 ≤ a := sum_nonneg fun _ hi => (mem_filter.mp hi).2.le
  have hc : 0 ≤ c := sum_nonneg fun _ hi => neg_nonneg.mpr (mem_filter.mp hi).2.le
  have hp : (h : ℝ) * a ≤ (P.card : ℝ) * c + y := positive_bound hover hsize hb
  have hn : (h : ℝ) * c ≤ (N.card : ℝ) * a + y := by
    have hb' (r : ρ) : ∑ i ∈ T with r ∈ S i, -x i = -b r := by rw [sum_neg_distrib, hb]
    simpa [a, c, P, N, y] using
      positive_bound hover hsize (x := fun i => -x i) (b := fun r => -b r) hb'
  have hpn : (P.card : ℝ) + N.card ≤ T.card := by
    have dis : Disjoint P N := by
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (not_lt_of_ge (mem_filter.mp hi).2.le) (mem_filter.mp hj).2
    have sub : P ∪ N ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have hu := card_le_card sub
    rw [card_union_of_disjoint dis] at hu
    exact_mod_cast hu
  have hl : ∑ i ∈ T, |x i| = a + c := by
    unfold a c P N
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (x i) 0 with hi|hi|hi
    · simp [hi, not_lt_of_ge hi.le, abs_of_neg hi]
    · simp [hi]
    · simp [hi, not_lt_of_ge hi.le, abs_of_pos hi]
  rw [hl]
  change _ ≤ 4 * y
  rcases (add_nonneg ha hc).eq_or_lt with he|he
  · rw [← he, mul_zero]
    unfold y
    positivity
  apply le_of_mul_le_mul_right _ he
  nlinarith only [mul_le_mul_of_nonneg_right hp ha, mul_le_mul_of_nonneg_right hn hc,
    mul_le_mul_of_nonneg_right hpn (mul_nonneg ha hc),
    mul_nonneg (show (0:ℝ) ≤ 2 * h + T.card by positivity) (sq_nonneg (a - c))]

/-- Fewer than twice the minimum column size suffices for injectivity. -/
theorem full_rank
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hsize : ∀ i ∈ T, h ≤ (S i).card)
    (hcard : T.card < 2 * h) (hz : ∀ r, ∑ i ∈ T with r ∈ S i, x i = 0) :
    ∀ i ∈ T, x i = 0 := by
  have hl := l1_bound hover hsize (b := fun _ => 0) hz
  simp only [abs_zero, sum_const_zero, mul_zero] at hl
  have hp : (0:ℝ) < 2 * h - T.card := sub_pos.mpr (by exact_mod_cast hcard)
  intro i hi
  by_contra hne
  have hs := (abs_pos.mpr hne).trans_le (single_le_sum (f := fun i => |x i|)
    (fun _ _ => abs_nonneg _) hi)
  exact (not_lt.mpr hl) (mul_pos hp hs)

#print axioms Erdos614.ColumnRank.positive_bound
#print axioms Erdos614.ColumnRank.l1_bound
#print axioms Erdos614.ColumnRank.full_rank
end Erdos614.ColumnRank
