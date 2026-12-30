module
public import OddStability

/-!
# A local plane-order edge bound from the completion argument

An overfull graph would have total deficiency strictly below q+1. The
trace of its correction is at least q+1, so the number of positive
off-diagonal entries is at most the number of negative entries. This
is the zero-loss sign budget. Nonnegativity then forces the total
deficiency to be at least the trace.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical

private theorem zero_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ)
    (entries : ∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1)
    (diag : ∀ i, 0 ≤ K i i) (total : (∑ i, ∑ j, K i j) ≤ ∑ j, K j j) :
    (∑ j, ((Signs.positive (fun i j => K i j) j).erase j).card) ≤
      (∑ j, (Signs.negative (fun i j => K i j) j).card) := by
  have e := sum_congr (s₁ := univ) rfl (fun j _ => Signs.erase_diagonal K entries diag j)
  rw [sum_add_distrib] at e
  have sw : (∑ j, ∑ i, K i j) = (∑ i, ∑ j, K i j) :=
    Finset.sum_comm (f := fun j i => K i j)
  have t := sw.le.trans total
  simp_rw [Signs.column_sum K entries, sum_sub_distrib] at t
  have h : (∑ j, (((Signs.positive (fun i j => K i j) j).erase j).card : ℝ)) ≤
      (∑ j, ((Signs.negative (fun i j => K i j) j).card : ℝ)) := by
    linarith only [e,t]
  exact_mod_cast h

theorem local_plane_bound {q : ℕ} (F : SimpleGraph (Fin (q^2+q+1)))
    (hf : Sparse F 2) (odd : q%2 = 1) (cap : ∀ i, F.degree i ≤ q+1)
    (hq : 1000000000000000000000 ≤ q)
    (many : 10000000000000000000*q ≤ (completeRows F q).card) :
    2*F.edgeFinset.card ≤ q*(q+1)^2 := by
  by_contra! high
  have low : W F q < (q : ℤ)+1 := by
    have hz : (q:ℤ)*(q+1)^2 < 2*(F.edgeFinset.card : ℤ) := by exact_mod_cast high
    rw [W]
    push_cast
    linarith only [hz]
  have hw : 33554432 * W F q ≤ 33554433 * (q : ℤ) := by omega
  have hx := no_X F q hf rfl cap hq hw many
  have inj := graph_injective F q hf rfl cap hq hw many
  obtain ⟨A,hA,_⟩ := graph_integer_correction F q hf rfl cap hq hw many
  have hk : CorrectionSpec F q A := hA
  have tr : (q:ℝ)+1 ≤ ∑ i, A i i :=
    completed_trace_bound F q A hf rfl cap hx inj hk (by omega) odd
  obtain ⟨entries,diag⟩ := correction_entries F q A (completed_binary F q A hf cap hx inj hk)
  have total : (∑ i, ∑ j, A i j) < (q:ℝ)+1 := by
    rw [correction_total F q A cap hk]
    exact_mod_cast low
  have budget := zero_budget A entries diag (total.le.trans tr)
  have nn := graph_nonnegative F q A hf rfl cap hq hw (b := 0) many hk budget
  apply (not_le_of_gt (total.trans_le tr))
  exact sum_le_sum fun i _ => single_le_sum (f := A i) (fun j _ => nn i j) (mem_univ i)

#print axioms local_plane_bound
end Erdos614.Odd.Plane
