module

public import OddSurvivors
public import OddProfile

/-!
# Single witnesses and the neighborhood of P

In Section 3, a high vertex with one low neighbor of deficiency two
misses precisely one vertex. The latter has no neighbor in P.
The exclusion itself works whenever the low neighbor is outside P.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {i y x v : Fin n}

/-- The signed missing mass of a single witness at order q²+q. -/
theorem single_u (free : Sparse G 2) (hn : n = q^2+q)
    (hi : Witness.Single G q i y) : u G i = delta G q y - 1 := by
  have h := Witness.accounting free hi
  rw [pow_two] at hn
  simp only [u, U, Matrix.of_apply, ← Nat.cast_sum, delta]
  omega

/-- Only the specified neighbor can contribute to the missing column
of a member of P. If the two vertices differ, the commutator exhausts
this contribution. -/
theorem single_no_miss_at_P (free : Sparse G 2)
    (hi : Witness.Single G q i y) (hx : x ∈ P G q) (hne : x ≠ y)
    (hxv : G.Adj x v) : U G i v = 0 := by
  have dx := (mem_P.mp hx).1
  have hix : ¬ G.Adj i x := by
    intro h
    have := hi.rest x (mem_erase.mpr ⟨hne, (G.mem_neighborFinset i x).mpr h⟩)
    omega
  have hsum : (∑ z ∈ G.neighborFinset i, U G z x) = U G y x := by
    rw [← add_sum_erase _ _ ((G.mem_neighborFinset i y).mpr hi.linked)]
    have hz : (∑ z ∈ (G.neighborFinset i).erase y, U G z x) = 0 :=
      sum_eq_zero fun z hz => (U_symm G z x).trans (P_no_high_miss free hx (hi.rest z hz))
    rw [hz, add_zero]
  have h := commutator G q free i x
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply, ite_eq_right hix, sub_zero, one_mul, hsum] at h
  have hle := single_le_sum (f := U G i) (fun z _ => U_nonneg G i z)
    ((G.mem_neighborFinset x v).mpr hxv)
  have h1 : U G y x ≤ 1 := by simp only [U, Matrix.of_apply, Witness.miss]; omega
  have h0 := U_nonneg G i v
  have di := hi.full
  unfold delta at h
  omega

/-- If the sole low neighbor has deficiency two, every missed vertex avoids P. -/
theorem single_miss_avoids_P (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ z, G.degree z ≤ q+1) (hi : Witness.Single G q i y)
    (hy : delta G q y = 2) (hv : U G i v ≠ 0) :
    ∀ x ∈ P G q, ¬ G.Adj x v := by
  intro x hx hxv
  have hne : x ≠ y := by
    rintro rfl
    have := P_degree free hn cap hx
    unfold delta at hy
    omega
  exact hv (single_no_miss_at_P free hi hx hne hxv)

/-- Existence and uniqueness of the missing vertex, with the exclusion. -/
theorem single_unique_miss (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ z, G.degree z ≤ q+1) (hi : Witness.Single G q i y)
    (hy : delta G q y = 2) :
    ∃! v, U G i v = 1 ∧ ∀ x ∈ P G q, ¬ G.Adj x v := by
  have h : (∑ z, U G i z) = 1 := by rw [← u, single_u free hn hi, hy]; decide
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h]; decide :
    (∑ z, U G i z) ≠ 0)
  have hv1 : U G i v = 1 := by
    simp only [U, Matrix.of_apply, Witness.miss] at hv ⊢
    omega
  refine ⟨v, ⟨hv1, single_miss_avoids_P free hn cap hi hy hv⟩, ?_⟩
  intro w hw
  by_contra hne
  rw [← add_sum_erase _ _ (mem_univ v)] at h
  have hle := single_le_sum (f := U G i) (fun z _ => U_nonneg G i z)
    (mem_erase.mpr ⟨hne, mem_univ w⟩)
  rw [hw.1] at hle
  omega

#print axioms single_u
#print axioms single_no_miss_at_P
#print axioms single_miss_avoids_P
#print axioms single_unique_miss

end Erdos614.Odd
