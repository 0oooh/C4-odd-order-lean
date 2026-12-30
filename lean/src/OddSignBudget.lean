module
public import OddPositive

/-!
# The sign budget and the final row bound

Removing the diagonal leaves signed mass at most 2b. For a symmetric
nonnegative correction, every row's off-diagonal contribution reappears in
the other rows. The total budget therefore pays twice for that contribution.
-/

@[expose] public section
namespace Erdos614.Odd.Signs
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ) (q b : ℕ)

/-- A column sum counts positive entries minus negative entries. -/
theorem column_sum (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1) (j : ι) :
    (∑ i, K i j) = ((positive (fun i j => K i j) j).card : ℝ) -
      ((negative (fun i j => K i j) j).card : ℝ) := by
  rw [positive,negative,← sum_boole,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases entries i j with e|e|e <;> norm_num [e]

section
variable [DecidableEq ι]

theorem erase_diagonal (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (diag : ∀ i, 0 ≤ K i i) (j : ι) :
    (((positive (fun i j => K i j) j).erase j).card : ℝ) + K j j =
      ((positive (fun i j => K i j) j).card : ℝ) := by
  let P := positive (fun i j => K i j) j
  change ((P.erase j).card : ℝ) + K j j = P.card
  rcases (diag j).eq_or_lt with hz|hp
  · have hn : j ∉ P := fun h => (mem_filter.mp h).2.ne hz
    rw [erase_eq_of_notMem hn,← hz,add_zero]
  · have hone : K j j = 1 := by rcases entries j j with e|e|e <;> linarith
    rw [hone]
    exact_mod_cast card_erase_add_one (show j ∈ P from mem_filter.mpr ⟨mem_univ _,hp⟩)

/-- The ordered-pair version of P ≤ N+b. Symmetry is unnecessary for
this counting inequality. -/
theorem budget_real (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (diag : ∀ i, 0 ≤ K i i) (trace : (q:ℝ)+1 ≤ ∑ i, K i i)
    (total : (∑ i, ∑ j, K i j) = (q:ℝ)+1+2*b) :
    (∑ j, (((positive (fun i j => K i j) j).erase j).card : ℝ)) ≤
      (∑ j, ((negative (fun i j => K i j) j).card : ℝ)) + 2*b := by
  have e := sum_congr (s₁ := univ) rfl (fun j _ => erase_diagonal K entries diag j)
  rw [sum_add_distrib] at e
  have sw : (∑ j, ∑ i, K i j) = (∑ i, ∑ j, K i j) :=
    Finset.sum_comm (f := fun j i => K i j)
  have t := sw.trans total
  simp_rw [column_sum K entries, sum_sub_distrib] at t
  linarith only [e,trace,t]

theorem budget (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (diag : ∀ i, 0 ≤ K i i) (trace : (q:ℝ)+1 ≤ ∑ i, K i i)
    (total : (∑ i, ∑ j, K i j) = (q:ℝ)+1+2*b) :
    (∑ j, ((positive (fun i j => K i j) j).erase j).card) ≤
      (∑ j, (negative (fun i j => K i j) j).card) + 2*b := by
  exact_mod_cast budget_real K q b entries diag trace total

end

/-- The version with the same classical equality instance as Signs.nonnegative. -/
theorem budget_classical (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (diag : ∀ i, 0 ≤ K i i) (trace : (q:ℝ)+1 ≤ ∑ i, K i i)
    (total : (∑ i, ∑ j, K i j) = (q:ℝ)+1+2*b) :
    (∑ j, ((positive (fun i j => K i j) j).erase j).card) ≤
      (∑ j, (negative (fun i j => K i j) j).card) + 2*b :=
  budget K q b entries diag trace total

/-- Each off-diagonal row sum fits in half the available mass. -/
theorem off_diagonal_le (symm : Kᵀ = K) (nn : ∀ i j, 0 ≤ K i j)
    (trace : (q:ℝ)+1 ≤ ∑ i, K i i)
    (total : (∑ i, ∑ j, K i j) = (q:ℝ)+1+2*b) (i : ι) :
    (∑ j, K i j) - K i i ≤ b := by
  let f (r : ι) := ∑ t ∈ univ.erase r, K r t
  have row (r : ι) : K r r + f r = ∑ t, K r t := add_sum_erase _ _ (mem_univ r)
  have other : f i ≤ ∑ j ∈ univ.erase i, f j := by
    refine sum_le_sum fun j hj => ?_
    have ne := (mem_erase.mp hj).1
    have he : K i j = K j i := congrArg (fun M : Matrix ι ι ℝ => M j i) symm
    rw [he]
    exact single_le_sum (f := K j) (fun t _ => nn j t)
      (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
  have all := sum_congr (s₁ := univ) rfl (fun r _ => row r)
  rw [sum_add_distrib,total,← add_sum_erase _ f (mem_univ i)] at all
  linarith only [trace,all,other,row i]

theorem row_bound (symm : Kᵀ = K)
    (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (nn : ∀ i j, 0 ≤ K i j) (trace : (q:ℝ)+1 ≤ ∑ i, K i i)
    (total : (∑ i, ∑ j, K i j) = (q:ℝ)+1+2*b) (i : ι) :
    (∑ j, K i j) ≤ (b:ℝ)+1 := by
  have h := off_diagonal_le K q b symm nn trace total i
  rcases entries i i with e|e|e <;> linarith only [h,e]

#print axioms column_sum
#print axioms erase_diagonal
#print axioms budget_real
#print axioms budget
#print axioms budget_classical
#print axioms off_diagonal_le
#print axioms row_bound
end Erdos614.Odd.Signs
