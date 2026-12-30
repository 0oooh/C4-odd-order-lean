module

public import Witness

/-!
# Signed deficiencies and the missing-pair matrix

For the complement with no four-cycle, these are the three identities
in (1) of the odd-order argument. The correction term for arbitrary order
also gives the formulas at the order of a projective plane.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Signed deficiency relative to degree q+1. -/
def delta (i : Fin n) : ℤ := (q : ℤ) + 1 - G.degree i

/-- Missing-pair matrix, with zero diagonal. -/
def U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => Witness.miss G i j

def u (i : Fin n) : ℤ := ∑ j, U G i j

def W : ℤ := (n : ℤ) * (q + 1 : ℤ) - 2 * G.edgeFinset.card

@[simp] theorem U_diag (i : Fin n) : U G i i = 0 := by
  simp [U, Witness.miss, Witness.slot]

theorem U_nonneg (i j : Fin n) : 0 ≤ U G i j := Int.natCast_nonneg _

theorem u_nonneg (i : Fin n) : 0 ≤ u G i :=
  sum_nonneg fun _ _ => U_nonneg G _ _

theorem sum_delta : (∑ i, delta G q i) = W G q := by
  simp only [delta, W, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

private theorem square_entry (h : Sparse G 2) (i j : Fin n) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j =
    1 - U G i j + if i = j then (G.degree i : ℤ) - 1 else 0 := by
  by_cases e : i = j
  · subst j
    rw [SimpleGraph.adjMatrix_mul_self_apply_self, U_diag, ite_eq_left rfl]
    ring
  have hc : Witness.paths G i j =
      ∑ v ∈ G.neighborFinset i, if G.Adj v j then 1 else 0 := by
    rw [Witness.paths, ← Set.toFinset_card, ← card_filter]
    congr 1
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, mem_filter,
      SimpleGraph.mem_neighborFinset, G.adj_comm v j]
  have hp : (G.adjMatrix ℤ * G.adjMatrix ℤ) i j = (Witness.paths G i j : ℤ) := by
    rw [SimpleGraph.adjMatrix_mul_apply, hc]
    simp [SimpleGraph.adjMatrix_apply]
  have hb := Witness.bound h i j
  rw [hp, ite_eq_right e]
  simp only [U, Matrix.of_apply, Witness.miss, Witness.slot, ite_eq_right e] at hb ⊢
  omega

theorem adjacency (h : Sparse G 2) :
    G.adjMatrix ℤ * G.adjMatrix ℤ =
      (q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + Matrix.of (fun _ _ => (1 : ℤ)) -
        Matrix.diagonal (delta G q) - U G := by
  ext i j
  rw [square_entry G h]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, delta]
  split <;> ring

theorem commutator (h : Sparse G 2) (i j : Fin n) :
    (G.adjMatrix ℤ * U G - U G * G.adjMatrix ℤ) i j =
      (1 - G.adjMatrix ℤ i j) * (delta G q j - delta G q i) := by
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j)
    (mul_assoc (G.adjMatrix ℤ) (G.adjMatrix ℤ) (G.adjMatrix ℤ))
  change (G.adjMatrix ℤ * G.adjMatrix ℤ * G.adjMatrix ℤ) i j =
    (G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ)) i j at e
  rw [SimpleGraph.mul_adjMatrix_apply, SimpleGraph.adjMatrix_mul_apply] at e
  simp only [square_entry G h, sum_add_distrib, sum_sub_distrib] at e
  simp [G.adj_comm j i] at e
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  unfold delta
  split <;> rename_i ha <;> simp [ha] at e ⊢ <;> omega

theorem row_general (h : Sparse G 2) (i : Fin n) :
    u G i = q * delta G q i + ((n : ℤ) - q * ((q : ℤ) + 1) - 1) +
      ∑ j ∈ G.neighborFinset i, delta G q j := by
  have e : (∑ j, (G.adjMatrix ℤ * G.adjMatrix ℤ) i j) =
      ∑ v ∈ G.neighborFinset i, (G.degree v : ℤ) := by
    simp only [SimpleGraph.adjMatrix_mul_apply]
    rw [sum_comm]
    simp [SimpleGraph.adjMatrix_apply, ← SimpleGraph.neighborFinset_eq_filter]
  simp only [square_entry G h, sum_add_distrib, sum_sub_distrib] at e
  simp at e
  simp only [u, delta, sum_sub_distrib, sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree]
  linear_combination -e

theorem row (h : Sparse G 2) (hn : n = q*q+q) (i : Fin n) :
    u G i = q * delta G q i - 1 + ∑ j ∈ G.neighborFinset i, delta G q j := by
  have en : (n : ℤ) = q * ((q : ℤ) + 1) := by
    exact_mod_cast (by rw [Nat.mul_add, Nat.mul_one, hn] : n = q * (q+1))
  rw [row_general G q h, en]
  ring

/-- The degree-weighted total of any values is their sum over neighborhoods. -/
theorem sum_neighbors (f : Fin n → ℤ) :
    (∑ i, ∑ j ∈ G.neighborFinset i, f j) = ∑ j, (G.degree j : ℤ) * f j := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _i ∈ G.neighborFinset j, f j := by
      simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter, G.adj_comm j]
    _ = _ := by rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

theorem variance_general (h : Sparse G 2) :
    (∑ i, (u G i + delta G q i ^ 2)) =
    (2 * (q : ℤ) + 1) * W G q + n * ((n : ℤ) - q * ((q : ℤ) + 1) - 1) := by
  have e (i : Fin n) : (G.degree i : ℤ) * delta G q i + delta G q i ^ 2 =
      ((q : ℤ) + 1) * delta G q i := by
    unfold delta
    ring
  simp only [row_general G q h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_neighbors]
  rw [add_assoc, ← sum_add_distrib]
  simp_rw [e, ← mul_sum, sum_delta]
  ring

theorem variance (h : Sparse G 2) (hn : n = q*q+q) :
    (∑ i, (u G i + delta G q i ^ 2)) = (2 * (q : ℤ) + 1) * W G q - n := by
  have en : (n : ℤ) = q * ((q : ℤ) + 1) := by
    exact_mod_cast (by rw [Nat.mul_add, Nat.mul_one, hn] : n = q * (q+1))
  rw [variance_general G q h, en]
  ring

/-- A zero row of U removes the second term of AU−UA. -/
theorem zero_row_commutator (h : Sparse G 2) {i : Fin n} (hi : u G i = 0) (j : Fin n) :
    (∑ v ∈ G.neighborFinset i, U G v j) =
      if G.Adj i j then 0 else delta G q j - delta G q i := by
  have hz (v : Fin n) : U G i v = 0 := by
    have hle : U G i v ≤ u G i :=
      single_le_sum (f := U G i) (fun _ _ => U_nonneg G i _) (mem_univ v)
    exact le_antisymm (hle.trans_eq hi) (U_nonneg G i v)
  have e := commutator G q h i j
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply] at e
  by_cases ha : G.Adj i j <;> simpa [ha, hz] using e

/-- In particular a high vertex with no misses sees every excessive vertex. -/
theorem zero_row_adj (h : Sparse G 2) {i j : Fin n} (hi : u G i = 0)
    (hlt : delta G q j < delta G q i) : G.Adj i j := by
  by_contra hn
  have e := zero_row_commutator G q h hi j
  rw [ite_eq_right hn] at e
  exact (sub_neg.mpr hlt).not_ge
    (e ▸ (sum_nonneg (s := G.neighborFinset i) (f := fun v => U G v j)
      fun _ _ => U_nonneg G _ _))

/-- Formula (5) of the odd-order proof, for any two equal deficiencies. -/
theorem zero_row_neighbor (h : Sparse G 2) {i j v : Fin n} (hi : u G i = 0)
    (he : delta G q j = delta G q i) (hv : G.Adj i v) : U G v j = 0 := by
  have e := zero_row_commutator G q h hi j
  simp only [he, sub_self, ite_self] at e
  have hle : U G v j ≤ ∑ w ∈ G.neighborFinset i, U G w j :=
    single_le_sum (f := fun w => U G w j) (fun _ _ => U_nonneg G _ _)
      ((G.mem_neighborFinset i v).mpr hv)
  exact le_antisymm (hle.trans_eq e) (U_nonneg G v j)

#print axioms sum_delta
#print axioms adjacency
#print axioms row_general
#print axioms row
#print axioms variance_general
#print axioms variance
#print axioms commutator
#print axioms zero_row_commutator
#print axioms zero_row_adj
#print axioms zero_row_neighbor

end
end Erdos614.Odd
