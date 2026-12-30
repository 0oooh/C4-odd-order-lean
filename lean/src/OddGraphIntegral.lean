module

public import OddLinear
public import OddIntegral
public import OddObstruction
public import OddRankSmall

/-!
# The integral correction on the low vertices at plane order

Use the incidence rows R and the integer missing-pair block. The two tests
in OddRankSmall leave enough room to discard every row meeting any
exceptional column while retaining 19q/20 entries, rounded down.
-/

public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private theorem column_mass (i : ↥(L G q)) :
    (∑ r, |(missingBlock G q r i : ℝ)|) ≤ (u G i : ℝ) := by
  have he (r : ↥(R G q)) : |(missingBlock G q r i : ℝ)| = (U G i r : ℝ) := by
    simp only [missingBlock, Matrix.of_apply, U_symm G r.val i.val]
    exact abs_of_nonneg (by exact_mod_cast U_nonneg G i r)
  simp_rw [he]
  have h : (∑ r : ↥(R G q), U G i r) ≤ u G i := by
    refine le_trans (sum_attach (R G q) (U G i)).le ?_
    exact sum_le_univ_sum_of_nonneg fun r => U_nonneg G i r
  exact_mod_cast h

private theorem ordinary_mass (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2 * (q : ℤ))
    (i : ↥(L G q)) (hi : 64 * delta G q i < q) :
    (∑ r, |(missingBlock G q r i : ℝ)|) ≤ (q : ℝ)*(q/32) + 2*q := by
  have hd : 32 * delta G q i ≤ (q : ℤ) := by omega
  have he : 32 * u G i ≤ (q : ℤ)*q+64*q := by
    rw [plane_row G q hf hn]
    have ht : (∑ j ∈ G.neighborFinset i, delta G q j) ≤ W G q := by
      rw [← sum_delta]
      exact sum_le_univ_sum_of_nonneg fun j => delta_nonneg cap j
    linarith only [ht,hw,mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg q)]
  have hr : 32 * (u G i : ℝ) ≤ (q : ℝ)*q+64*q := by exact_mod_cast he
  exact (column_mass G q i).trans (by linarith only [hr])

private theorem graph_gap (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ)) :
    9*(q : ℝ) ≤ 10*(2*((19*q/20 : ℕ) : ℝ) - Fintype.card ↥(L G q) + q/40) := by
  have h := low_size G q cap
  have e : 40*(L G q).card + 35*q ≤ 80*(19*q/20) := by omega
  have e' : 40*((L G q).card : ℝ) + 35*q ≤ 80*((19*q/20 : ℕ) : ℝ) := by exact_mod_cast e
  rw [Fintype.card_coe]
  linarith only [e']

private theorem low_subset_compl : L G q ⊆ (R G q)ᶜ := by
  intro i hi
  refine mem_compl.mpr fun h => ?_
  have lo := (mem_lowSet G q).mp hi
  have full := (mem_H G q).mp ((mem_R G q).mp h).1
  omega

/-- Injectivity on the low block, for use in the completion step. -/
theorem graph_injective (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ))
    (many : 10000000000000000000*q ≤ (C G q).card) :
    Function.Injective (incidenceBlock G q).mulVec := by
  have := low_size G q cap
  exact restricted_injective G q
    (rank_small G q hf hn cap hq hw many _ (low_subset_compl G q) (by omega))

/-- The unique symmetric correction on the low block is integral. -/
theorem graph_integer_correction (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ))
    (many : 10000000000000000000*q ≤ (C G q).card) :
    ∃! K : Matrix ↥(L G q) ↥(L G q) ℝ,
      (incidenceBlock G q * K = (missingBlock G q).map Int.cast ∧
        Kᵀ = K ∧ K *ᵥ (fun _ => 1) = (fun i : ↥(L G q) => (delta G q i : ℝ))) ∧
      ∀ i j, ∃ z : ℤ, K i j = (z : ℝ) := by
  have hw' : W G q ≤ 2*(q : ℤ) := by omega
  have sub := low_subset_compl G q
  obtain ⟨test, size⟩ := column_sizes G q hf hn cap hq hw many (L G q) sub
  have hr : (128 : ℝ) ≤ q := by exact_mod_cast (show 128 ≤ q by omega)
  refine integer_correction (fun j : ↥(L G q) => columnRows G q j)
    (exceptionalColumns G q (L G q))
    (incidenceBlock G q) ?_ (missingBlock G q) (fun i : ↥(L G q) => (delta G q i : ℝ))
    (restricted_comm G q hf cap) (restricted_sums G q hf hn cap)
    ?_ test size
    (q := q) (w := 2*q) (loss := (q : ℝ)/40) (by linarith only [hr])
    ?_ (by linarith) (graph_gap G q cap hq hw) ?_
  · intro r i
    simp [incidenceBlock]
  · intro i j ne
    exact column_overlap G q hf (fun e => ne (Subtype.ext e))
  · linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg q)]
  · intro i hi
    exact ordinary_mass G q hf hn cap hw' i (regular_delta G q sub i hi)

#print axioms graph_injective
#print axioms graph_integer_correction

end
end Erdos614.Odd.Plane
