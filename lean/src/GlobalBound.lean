module

public import Marking

/-!
# A global edge bound for the complementary condition in Erdős 614

Two distinct vertices with k common neighbors would give a supported
set of k+2 vertices. Counting ordered paths with two edges and applying
Cauchy–Schwarz then bounds the total number of edges for every n.
-/

@[expose] public section
namespace Erdos614
open scoped Classical
open Finset
variable {n k : ℕ} (G : SimpleGraph (Fin n))

/-- A copy of the complete bipartite graph with parts of sizes 2 and k
is forbidden, even if there are extra edges within its parts. -/
theorem codegree_bound (hk : 2 ≤ k) (hG : Sparse G k) {x y : Fin n} (hxy : x ≠ y) :
    Fintype.card (G.commonNeighbors x y) ≤ k - 1 := by
  rw [← Set.toFinset_card]
  by_contra! hc
  obtain ⟨s, hs, cs⟩ := exists_subset_card_eq
    (show k ≤ (G.commonNeighbors x y).toFinset.card by omega)
  have hadj (v) (hv : v ∈ s) : G.Adj x v ∧ G.Adj y v :=
    G.mem_commonNeighbors.mp (Set.mem_toFinset.mp (hs hv))
  have hx : x ∉ s := fun h => (hadj x h).1.ne rfl
  have hy : y ∉ s := fun h => (hadj y h).2.ne rfl
  let u := insert x (insert y s)
  have cu : u.card = k + 2 := by
    simp [u, hxy, hx, hy, cs]
  have hsu : s ⊆ u := (subset_insert _ _).trans (subset_insert _ _)
  have supported : Supported G u := by
    intro v hv
    rw [countAt_filter]
    rcases mem_insert.mp hv with rfl | hv
    · rw [← cs] at hk
      exact hk.trans (card_le_card fun z hz => mem_filter.mpr ⟨hsu hz, (hadj z hz).1⟩)
    rcases mem_insert.mp hv with rfl | hv
    · rw [← cs] at hk
      exact hk.trans (card_le_card fun z hz => mem_filter.mpr ⟨hsu hz, (hadj z hz).2⟩)
    have hp : ({x,y} : Finset (Fin n)) ⊆ u.filter (G.Adj v) := by
      refine insert_subset (mem_filter.mpr ⟨mem_insert_self _ _, (hadj v hv).1.symm⟩) ?_
      exact singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), (hadj v hv).2.symm⟩)
    simpa [hxy] using card_le_card hp
  obtain ⟨v, hv⟩ := hG u cu
  rw [degree_eq_countAt] at hv
  have hh := supported v v.prop
  omega

/-- Count paths starting at x, first by their final vertex and then by
their middle vertex. The second step may not return to x. -/
theorem codegree_row (x : Fin n) :
    ∑ y ∈ univ.erase x, Fintype.card (G.commonNeighbors x y) =
    ∑ v ∈ G.neighborFinset x, (G.degree v - 1) := by
  have h (y : Fin n) : Fintype.card (G.commonNeighbors x y) =
      ∑ v ∈ G.neighborFinset x, if G.Adj v y then 1 else 0 := by
    rw [← Set.toFinset_card, ← card_filter]
    congr 1
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, mem_filter,
      SimpleGraph.mem_neighborFinset, G.adj_comm v y]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hx : x ∈ G.neighborFinset v :=
    (G.mem_neighborFinset v x).mpr ((G.mem_neighborFinset x v).mp hv).symm
  have he : (univ.erase x).filter (G.Adj v) = (G.neighborFinset v).erase x := by
    ext y
    simp
  rw [← card_filter, he, card_erase_of_mem hx, SimpleGraph.card_neighborFinset_eq_degree]

/-- The sum of the codegrees over ordered pairs of distinct vertices. -/
theorem sum_codegrees :
    (∑ x, ∑ y ∈ univ.erase x, Fintype.card (G.commonNeighbors x y)) =
    ∑ v, G.degree v * (G.degree v - 1) := by
  simp_rw [codegree_row, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ _x ∈ G.neighborFinset v, (G.degree v - 1) := by
      simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter, G.adj_comm v]
    _ = _ := by rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_product_bound (hk : 2 ≤ k) (hG : Sparse G k) :
    (∑ v, G.degree v * (G.degree v - 1)) ≤ (k - 1) * n * (n - 1) := by
  rw [← sum_codegrees]
  calc
    _ ≤ ∑ x : Fin n, ∑ _y ∈ univ.erase x, (k - 1) := by
      exact sum_le_sum fun _ _ => sum_le_sum fun _ hy =>
        codegree_bound G hk hG (mem_erase.mp hy).1.symm
    _ = _ := by
      simp only [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
      ring

/-- A quadratic inequality valid without a restriction on n/k. -/
theorem global_edge_bound (hk : 2 ≤ k) (hG : Sparse G k) :
    4 * G.edgeFinset.card ^ 2 ≤
      2 * n * G.edgeFinset.card + (k - 1) * n^2 * (n - 1) := by
  have e (d : ℕ) : d ^ 2 = d + d * (d - 1) := by
    cases d with
    | zero => rfl
    | succ a =>
      rw [Nat.succ_sub_one]
      ring
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => G.degree v)
  rw [card_univ, Fintype.card_fin, Nat.cast_id, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  simp_rw [e (G.degree _), sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  calc
    _ = (2 * G.edgeFinset.card)^2 := by ring
    _ ≤ n * (2 * G.edgeFinset.card + (k - 1) * n * (n - 1)) :=
      h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (degree_product_bound G hk hG) _))
    _ = _ := by ring

/-- The integer upper bound obtained by completing the square. -/
theorem global_edge_bound_sqrt (hk : 2 ≤ k) (hG : Sparse G k) :
    G.edgeFinset.card ≤ (n + Nat.sqrt (n^2 * (1 + 4 * (k - 1) * (n - 1)))) / 4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), Nat.mul_comm _ 4, Nat.add_comm n,
    ← Nat.sub_le_iff_le_add, Nat.le_sqrt']
  rcases le_total (4 * G.edgeFinset.card) n with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  have complete (a b : ℕ) (hab : b ≤ a) : (a - b)^2 + 2*b*a = a^2 + b^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    ring
  apply Nat.le_of_add_le_add_right (b := 2*n*(4 * G.edgeFinset.card))
  rw [complete _ _ h]
  calc
    _ = 4 * (4 * G.edgeFinset.card^2) + n^2 := by ring
    _ ≤ 4 * (2 * n * G.edgeFinset.card + (k - 1) * n^2 * (n - 1)) + n^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (global_edge_bound G hk hG)) _
    _ = _ := by ring

#print axioms Erdos614.codegree_bound
#print axioms Erdos614.sum_codegrees
#print axioms Erdos614.degree_product_bound
#print axioms Erdos614.global_edge_bound
#print axioms Erdos614.global_edge_bound_sqrt
end Erdos614
