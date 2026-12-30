module
public import ColumnRank
/-!
# Rounding sparse incidence systems

If a matrix has binary entries, pairwise column overlaps at most one,
and sufficiently many ones per column, a short real solution with
integer right-hand side is integral.
-/
public section
namespace Erdos614.ColumnRank
open Finset
variable {ι ρ : Type*} [DecidableEq ρ] [Fintype ρ] {T : Finset ι}
  {S : ι → Finset ρ} {h : ℕ} {x : ι → ℝ}

omit [Fintype ρ] in
private theorem loss
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    {z : ι → ℝ} (hz : ∀ i ∈ T, |z i| ≤ 1/2)
    {D : Finset ρ}
    (hn : ∀ r ∈ D, 1 ≤ |∑ i ∈ T with r ∈ S i, z i|) (j : ι) (hj : j ∈ T) :
    ((S j ∩ D).card : ℝ) ≤ 2 * ∑ i ∈ T, |z i| := by
  classical
  let E := S j ∩ D
  have hr (r : ρ) (he : r ∈ E) :
      (1:ℝ)/2 ≤ ∑ i ∈ T.erase j, if r ∈ S i then |z i| else 0 := by
    obtain ⟨hrj, hrD⟩ := mem_inter.mp he
    have ha := (hn r hrD).trans (abs_sum_le_sum_abs _ _)
    rw [sum_filter, ← add_sum_erase _ _ hj, ite_eq_left hrj] at ha
    linarith [hz j hj]
  have hsum : (↑E.card:ℝ) * (1/2) ≤ ∑ i ∈ T.erase j, |z i| := by
    calc
      _ = ∑ _r ∈ E, (1:ℝ)/2 := by simp
      _ ≤ ∑ r ∈ E, ∑ i ∈ T.erase j, if r ∈ S i then |z i| else 0 :=
        sum_le_sum hr
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hne, hiT⟩ := mem_erase.mp hi
        have hsub : E.filter (fun r => r ∈ S i) ⊆ S j ∩ S i :=
          fun r hr => mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
        have hone := (card_le_card hsub).trans (hover j hj i hiT hne.symm)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hone)
  have hle : ∑ i ∈ T.erase j, |z i| ≤ ∑ i ∈ T, |z i| :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _
  change (E.card : ℝ) ≤ _
  linarith

/-- A small real solution to a sparse system with an integral right-hand
side coincides with its componentwise nearest integer. -/
theorem integral
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hsize : ∀ i ∈ T, h ≤ (S i).card)
    (hgap : (T.card:ℝ) + 4 * (∑ i ∈ T, |x i|) < 2 * h)
    {b : ρ → ℤ} (hb : ∀ r, ∑ i ∈ T with r ∈ S i, x i = (b r : ℝ)) :
    ∀ i ∈ T, x i = (round (x i) : ℝ) := by
  classical
  let z := fun i => x i - (round (x i) : ℝ)
  let w := fun r => b r - ∑ i ∈ T with r ∈ S i, round (x i)
  have hw (r : ρ) : ∑ i ∈ T with r ∈ S i, z i = (w r : ℝ) := by
    simp only [z, w, sum_sub_distrib, hb, Int.cast_sub, Int.cast_sum]
  let D := univ.filter fun r => w r ≠ 0
  have hn : ∀ r ∈ D, 1 ≤ |∑ i ∈ T with r ∈ S i, z i| := by
    intro r hr
    rw [hw]
    exact_mod_cast Int.one_le_abs (mem_filter.mp hr).2
  have hsum : ∑ i ∈ T, |z i| ≤ ∑ i ∈ T, |x i| :=
    sum_le_sum fun i _ => by simpa [z] using round_le (x i) 0
  let S' := fun i => S i \ D
  have hs (i) (hi : i ∈ T) : T.card / 2 + 1 ≤ (S' i).card := by
    have hl := loss hover (fun k _ => abs_sub_round (x k)) hn i hi
    have he : ((S' i).card:ℝ) + ((S i ∩ D).card:ℝ) = (S i).card := by
      exact_mod_cast card_sdiff_add_card_inter (S i) D
    have hu : (h:ℝ) ≤ (S i).card := by exact_mod_cast hsize i hi
    have hk : (T.card:ℝ) < 2 * (S' i).card := by linarith
    have hk' : T.card < 2 * (S' i).card := by exact_mod_cast hk
    omega
  have hover' (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) :
      (S' i ∩ S' j).card ≤ 1 :=
    (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (hover i hi j hj hne)
  have hz (r : ρ) : ∑ i ∈ T with r ∈ S' i, z i = 0 := by
    by_cases hr : r ∈ D
    · simp [S', hr]
    · have e : w r = 0 := by simpa [D] using hr
      simpa [S', hr, e] using hw r
  intro i hi
  have hzero := full_rank hover' hs (by omega) hz i hi
  exact sub_eq_zero.mp hzero

/-- An integral target with sufficiently small total absolute value
admits only integral solutions in the stated column range. -/
theorem sparse_target
    (hover : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hsize : ∀ i ∈ T, h ≤ (S i).card)
    (hcard : T.card < 2 * h)
    {b : ρ → ℤ} (hb : ∀ r, ∑ i ∈ T with r ∈ S i, x i = (b r : ℝ))
    (hs : 16 * (∑ r, |(b r : ℝ)|) < (2 * (h : ℝ) - T.card)^2) :
    ∀ i ∈ T, x i = (round (x i) : ℝ) := by
  refine integral hover hsize ?_ hb
  have hp : (0:ℝ) < 2 * h - T.card := sub_pos.mpr (by exact_mod_cast hcard)
  have hl := l1_bound hover hsize (b := fun r => (b r : ℝ)) hb
  apply lt_of_mul_lt_mul_left _ hp.le
  nlinarith only [hl, hs]

#print axioms Erdos614.ColumnRank.integral
#print axioms Erdos614.ColumnRank.sparse_target
end Erdos614.ColumnRank
