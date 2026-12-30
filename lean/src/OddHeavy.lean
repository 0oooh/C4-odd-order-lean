module

public import OddSupports

/-!
# High vertices with large missing-pair counts

An additional neighborhood repeats at most one vertex per previous
neighborhood. The resulting weighted overlap bound counts unordered
pairs and charges at most 36 repeated weights for nine vertices.
-/

public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private theorem repeated_neighbors (hf : Sparse G 2) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) :
    (G.neighborFinset i ∩ S.biUnion (fun j => G.neighborFinset j)).card ≤ S.card := by
  rw [inter_biUnion]
  refine card_biUnion_le.trans ?_
  have one (j : Fin n) (hj : j ∈ S) :
      (G.neighborFinset i ∩ G.neighborFinset j).card ≤ 1 := by
    have e : G.neighborFinset i ∩ G.neighborFinset j = (G.commonNeighbors i j).toFinset := by
      ext v
      simp [SimpleGraph.mem_commonNeighbors]
    rw [e, Set.toFinset_card]
    exact codegree_bound G (by decide) hf (fun h => hi (h.symm ▸ hj))
  simpa using sum_le_sum one

/-- An upper bound on each weight controls the excess over the union.
The factor of two clears the denominator in the number of unordered pairs. -/
theorem weighted_overlap (hf : Sparse G 2) (f : Fin n → ℤ)
    (hmax : ∀ j, f j ≤ (q : ℤ)) (S : Finset (Fin n)) :
    2 * (∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f j) ≤
      2 * (∑ j ∈ S.biUnion (fun i => G.neighborFinset i), f j) +
        (S.card : ℤ) * ((S.card : ℤ) - 1) * q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let A := G.neighborFinset i
    let B := S.biUnion (fun j => G.neighborFinset j)
    have hc : (A ∩ B).card ≤ S.card := repeated_neighbors G hf hi
    have hr : (∑ j ∈ A ∩ B, f j) ≤ (S.card : ℤ) * q := by
      refine (sum_le_sum fun j _ => hmax j).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Int.natCast_nonneg _)
    have hu : (∑ j ∈ A ∪ B, f j) + (∑ j ∈ A ∩ B, f j) =
        (∑ j ∈ A, f j) + (∑ j ∈ B, f j) := sum_union_inter
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    change 2 * ((∑ j ∈ A, f j) + _) ≤ 2 * (∑ j ∈ A ∪ B, f j) + _
    change _ ≤ 2 * (∑ j ∈ B, f j) + _ at ih
    linarith only [hu,hr,ih]

theorem heavy_bound (hf : Sparse G 2) (hn : n = q^2+q+1) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 0 < q) (hw : 32*W G q ≤ 33*(q : ℤ))
    (small : ∀ i, 1024*delta G q i ≤ (q:ℤ)) :
    ((H G q).filter (fun i => (q:ℤ) ≤ 8*u G i)).card ≤ 8 := by
  by_contra! hh
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hh)
  let f := fun j => 1024 * delta G q j
  have hrow (i) (hi : i ∈ S) : 128 * (q : ℤ) ≤ ∑ j ∈ G.neighborFinset i, f j := by
    obtain ⟨hhigh,heavy⟩ := mem_filter.mp (hs hi)
    rw [mem_H] at hhigh
    have hz : delta G q i = 0 := by unfold delta; omega
    rw [plane_row G q hf hn, hz, mul_zero, zero_add] at heavy
    unfold f
    rw [← mul_sum]
    omega
  have hl := sum_le_sum hrow
  have hu := weighted_overlap G q hf f small S
  have ht : (∑ j ∈ S.biUnion (fun i => G.neighborFinset i), f j) ≤ 1024 * W G q := by
    rw [← sum_delta, mul_sum]
    exact sum_le_univ_sum_of_nonneg fun j => mul_nonneg (by decide) (delta_nonneg cap j)
  rw [sum_const, nsmul_eq_mul] at hl
  norm_num [hc] at hl hu
  omega

#print axioms weighted_overlap
#print axioms heavy_bound

end Erdos614.Odd.Plane
