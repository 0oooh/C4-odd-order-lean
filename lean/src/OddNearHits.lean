module

public import OddSingleMiss

/-!
# Missing pairs incident to deficiency-two neighbors of P

Each such vertex misses at least 2q − |L| high vertices. Single witnesses
at deficiency-two vertices cannot account for any of these missing pairs.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def hitTwo := (lowSet G q).filter fun y =>
  delta G q y = 2 ∧ ∃ x ∈ P G q, G.Adj x y

theorem hit_two_bound (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (D : Finset (Fin n))
    (clean : ∀ i ∈ D, ∃ y, Witness.Single G q i y ∧ delta G q y = 2) :
    (2*(q:ℤ)-(lowSet G q).card) * (hitTwo G q).card ≤
      ∑ i ∈ ((lowSet G q)ᶜ \ D), u G i := by
  have lower (y : Fin n) (hy : y ∈ hitTwo G q) :
      2*(q:ℤ)-(lowSet G q).card ≤ ∑ i ∈ ((lowSet G q)ᶜ \ D), U G i y := by
    obtain ⟨hL,h2,x,hx,hxy⟩ := mem_filter.mp hy
    have ue := row G q free (by simpa [pow_two] using hn) y
    have nn : 0 ≤ ∑ j ∈ G.neighborFinset y, delta G q j :=
      sum_nonneg fun j _ => delta_nonneg cap j
    rw [h2,u,← sum_add_sum_compl (lowSet G q),← add_sum_erase _ _ hL,U_diag] at ue
    have low : (∑ i ∈ (lowSet G q).erase y, U G y i) ≤
        (((lowSet G q).erase y).card : ℤ) := by
      have h (i : Fin n) (_hi : i ∈ (lowSet G q).erase y) : U G y i ≤ 1 := by
        simp only [U, Matrix.of_apply, Witness.miss]
        omega
      simpa using sum_le_sum h
    have high : (∑ i ∈ ((lowSet G q)ᶜ \ D), U G i y) =
        ∑ i ∈ (lowSet G q)ᶜ, U G y i := by
      simp_rw [U_symm G y]
      apply sum_subset sdiff_subset
      intro i hi h
      have hd : i ∈ D := by
        by_contra hnD
        exact h (mem_sdiff.mpr ⟨hi,hnD⟩)
      obtain ⟨z,hiz,hz⟩ := clean i hd
      by_contra hne
      exact single_miss_avoids_P free hn cap hiz hz hne x hx hxy
    have hc := card_erase_add_one hL
    omega
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum lower).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_univ_sum_of_nonneg (U_nonneg G i)

#print axioms hit_two_bound

end
end Erdos614.Odd.Cover
