module
public import OddSingleMiss

/-!
# Deficiency mass outside the selected vertices of deficiency two

A surviving vertex of deficiency one has a single witness with no
missing entries, so belongs to P. On S, twice the deficiency plus the
allowances 4 at deficiency one and 2 at deficiency two always covers 6.
Summing and using the total deficiency budget bounds the remaining mass.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem outside_two (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {S : Finset (Fin n)} (low : S ⊆ lowSet G q) (size : q ≤ S.card)
    {h : ℕ} (room : (lowSet G q \ S).card + 2*h ≤ q) :
    (∑ i ∈ (lowSet G q \ (S.filter fun y => delta G q y = 2)), delta G q i) ≤
      4 * (((P G q).card : ℤ) + (S \ survivors G q S h).card) := by
  have sub : (S.filter fun i => delta G q i = 1) ⊆ P G q ∪ (S \ survivors G q S h) := by
    intro y hy
    obtain ⟨hyS,dy⟩ := mem_filter.mp hy
    by_cases hs : y ∈ survivors G q S h
    · obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt (many_singles G q free cap room hs))
      have si := (mem_singles G q).mp hi
      have ui : u G i = 0 := by rw [single_u free hn si,dy]; decide
      exact mem_union_left _ (mem_P.mpr ⟨(mem_lowSet G q).mp (low hyS),
        i,mem_completeRows_iff.mpr ⟨si.full,ui⟩,si.linked⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hyS,hs⟩)
  have one := (card_le_card sub).trans (card_union_le _ _)
  have charge (i : Fin n) (hi : i ∈ S) :
      (6 : ℤ) ≤ 2 * delta G q i + (if delta G q i = 1 then 4 else 0) +
        (if delta G q i = 2 then 2 else 0) := by
    have := low_delta G q (low hi)
    split_ifs <;> omega
  have cost := sum_le_sum charge
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter] at cost
  simp only [sum_const,nsmul_eq_mul] at cost
  have mass := sum_le_sum_of_subset_of_nonneg (f := delta G q) low
    (fun y _ _ => delta_nonneg cap y)
  rw [sum_low_delta G q cap] at mass
  have total := sum_sdiff (f := delta G q) ((filter_subset (fun i => delta G q i = 2) S).trans low)
  rw [sum_low_delta G q cap] at total
  have two := sum_congr (s₁ := S.filter fun i => delta G q i = 2) rfl
    (fun _ hy => (mem_filter.mp hy).2)
  rw [two,sum_const,nsmul_eq_mul] at total
  omega

#print axioms outside_two
end Erdos614.Odd.Cover
