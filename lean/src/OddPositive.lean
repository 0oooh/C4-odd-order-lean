module
public import OddSigns

/-!
# From nonnegative high-row totals to nonnegative corrections

The positive entries of each column occupy at most its remaining
capacity. The budget counts each off-diagonal pair twice.
-/
@[expose] public section
namespace Erdos614.Odd.Signs
open Finset
open scoped Classical
variable {ι ρ : Type} [Fintype ι]
noncomputable def positive (K : ι → ι → ℝ) (j : ι) := univ.filter fun i => 0 < K i j
noncomputable def negative (K : ι → ι → ℝ) (j : ι) := univ.filter fun i => K i j < 0

theorem nonnegative (K : ι → ι → ℝ) (H : ι → Finset ρ)
    (B : Finset ι) (q b m : ℕ)
    (symm : ∀ i j, K i j = K j i)
    (overlap : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1)
    (totals : ∀ r j, 0 ≤ ∑ i with r ∈ H i, K i j)
    (capacity : ∀ j, (positive K j).card + (H j).card ≤ q+1)
    (regular : ∀ j ∉ B, q+3 ≤ 2*(H j).card)
    (support : ∀ j, m ≤ (H j).card)
    (budget : (∑ j, ((positive K j).erase j).card) ≤
      (∑ j, (negative K j).card) + 2*b)
    (large : 2*B.card + 2*b + 1 < m) :
    ∀ i j, 0 ≤ K i j := by
  have witnesses (i j : ι) (hij : i ∈ negative K j) (r : ρ) (hr : r ∈ H i) :
      ∃ k ∈ positive K j, k ≠ i ∧ r ∈ H k := by
    have hneg := (mem_filter.mp hij).2
    by_contra! no
    have hn : ∀ k ∈ univ.filter (fun a => r ∈ H a), K k j ≤ 0 := by
      intro k hk
      by_contra! pos
      have ne : k ≠ i := by intro e; subst k; linarith
      exact no k (mem_filter.mpr ⟨mem_univ _,pos⟩) ne (mem_filter.mp hk).2
    exact (not_lt_of_ge (totals r j)) (sum_neg' hn ⟨i,mem_filter.mpr ⟨mem_univ _,hr⟩,hneg⟩)
  have pay (i j : ι) (hij : i ∈ negative K j) :
      (H i).card ≤ ((positive K j).erase j).card + 1 := by
    apply charge H _ i j (fun k hk => overlap i k hk.symm)
    intro r hr
    obtain ⟨k,hk,ne,mem⟩ := witnesses i j hij r hr
    refine ⟨k,?_,ne,mem⟩
    by_cases he : k = j
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he,hk⟩))
  have hit (i j : ι) (hij : i ∈ negative K j) : i ∈ B ∨ j ∈ B := by
    by_contra! h
    have h₁ := regular i h.1
    have h₂ := regular j h.2
    have h₃ := pay i j hij
    have h₄ := capacity j
    have h₅ := card_le_card (erase_subset j (positive K j))
    omega
  have rev (i j : ι) (hij : i ∈ negative K j) : j ∈ negative K i := by
    exact mem_filter.mpr ⟨mem_univ _,(symm i j) ▸ (mem_filter.mp hij).2⟩
  have clean := no_negative (negative K) (fun j => (positive K j).erase j) B b m
    rev hit (fun i j hij => (support i).trans (pay i j hij)) budget large
  intro i j
  by_contra! neg
  have hi : i ∈ negative K j := mem_filter.mpr ⟨mem_univ _,neg⟩
  rw [clean] at hi
  exact notMem_empty _ hi

#print axioms Erdos614.Odd.Signs.nonnegative

end Erdos614.Odd.Signs
