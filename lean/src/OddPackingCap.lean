module

public import OddCap
public import OddTransfer

/-!
# Degree of the new vertex in a packing extension

The neighborhoods of the selected vertices fit in the original vertex set.
The total degree deficiency is too small for q+2 of them to fit.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical

theorem packing_cap {q B L : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (high : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q)
    (cap : ∀ x, G.degree x ≤ q+1) {D : Finset (Fin (q^2+q))}
    (pack : Packing G q B L D) : D.card ≤ q+1 := by
  have hd : (D : Set (Fin (q^2+q))).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro x hx y hy hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact Set.disjoint_left.mp (pack.disj x hx y hy hne)
      ((G.mem_neighborFinset x z).mp hz) ((G.mem_neighborFinset y z).mp hz')
  have room : ∑ x ∈ D, G.degree x ≤ q^2+q := by
    have h := card_le_univ (D.biUnion fun x => G.neighborFinset x)
    simpa only [card_biUnion hd, SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin] using h
  have cost : (∑ x ∈ D, delta G q x) ≤ 2*(q:ℤ)-2 := by
    refine le_trans ?_ (signed_budget G q free rfl high).2.1
    rw [← sum_delta]
    exact sum_le_univ_sum_of_nonneg fun x => delta_nonneg cap x
  simp only [delta, sum_sub_distrib, sum_const, nsmul_eq_mul] at cost
  by_contra! h
  have large := Nat.mul_le_mul_right (q+1) (show q+2 ≤ D.card by omega)
  zify at room large
  linarith only [room, large, cost]

#print axioms packing_cap

end Erdos614.Odd
