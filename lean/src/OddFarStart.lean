module

public import OddLightDense

/-!
# Preparing the far-branch auxiliary graph

A minimum-weight center from P supplies a selected set of size near q.
The cost of its incidences gives the good-row threshold for light_dense.
Separately, near saturation of the low-set cardinality makes every
missing row sparse, including those at low vertices.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private theorem enough_good {x : Fin n}
    (free : Sparse G 2) (hn : n = q^2+q) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)-2) (hq : 1000000 ≤ q)
    (dx : G.degree x = q) (light : (highMiss G q x).card ≤ 1)
    (size : q ≤ (selected G q x).card) (weight : 500*sigma G q x ≤ (q:ℤ)) :
    993*q^2 ≤ 1000*(good G q (selected G q x)).card := by
  have cost := C G q free hn cap dx light (by omega)
  rw [B_total] at cost
  have order : 1000000 ≤ (q:ℤ) := by omega
  have large : (q:ℤ) ≤ (selected G q x).card := by exact_mod_cast size
  have bound : 993*(q:ℤ)^2 ≤ 1000*((good G q (selected G q x)).card:ℤ) := by
    linarith only [cost,order,
      mul_le_mul_of_nonneg_right large (show (0:ℤ) ≤ q+1 by positivity),
      mul_le_mul_of_nonneg_left weight (show (0:ℤ) ≤ 2*q+1 by positivity),
      mul_le_mul_of_nonneg_right order (Int.natCast_nonneg q)]
  exact_mod_cast bound

theorem far_start (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^12 ≤ q) (many : 10^12*q ≤ (completeRows G q).card)
    (far : 10^5*(2*q-(lowSet G q).card) ≤ q) (hp : 1000*(P G q).card ≤ q) :
    ∃ S T : Finset (Fin n), Disjoint S T ∧ 1000*S.card ≤ 1002*q ∧
      1000*T.card ≤ 1002*q ∧
      98*q^2 ≤ 100*(∑ y ∈ S, (T.filter fun w => ∃ i, Twin G q i y w).card) := by
  norm_num at hq many far
  have positive : 0 < q := by omega
  have big := le_of_mul_le_mul_right (many.trans (completeRows_le free hn cap)) positive
  obtain ⟨x,hx,minimum⟩ := P_min free hn cap (card_pos.mp (by omega))
  have nn : 0 ≤ sigma G q x := sum_nonneg fun i _ => delta_nonneg cap i
  have weight : 500*sigma G q x ≤ (q:ℤ) := by
    have huge : (1000:ℤ) ≤ (P G q).card := by omega
    have a := (mul_le_mul_of_nonneg_right huge nn).trans (minimum.trans hw)
    omega
  have dx := P_degree free hn cap hx
  have zero : (highMiss G q x).card = 0 := by
    rw [card_eq_zero]
    exact filter_eq_empty_iff.mpr fun i _ hi => hi.2 (P_no_high_miss free hx hi.1)
  have eq := selected_size G q free hn cap dx
  have size : q ≤ (selected G q x).card := by omega
  have low : selected G q x ⊆ lowSet G q :=
    fun _ hy => (mem_lowSet G q).mpr (selected_low G q dx hy)
  have small : (lowSet G q \ selected G q x).card ≤ q := by
    have count := sum_le_sum (s := lowSet G q) fun i hi => low_delta G q hi
    rw [sum_low_delta G q cap,sum_const,nsmul_eq_mul,mul_one] at count
    rw [card_sdiff_of_subset low]
    omega
  have good_count := enough_good G q free hn cap hw (by omega) dx (by omega) size weight
  exact ⟨selected G q x,lowSet G q \ selected G q x,Finset.disjoint_sdiff,
    by omega,by omega,light_dense G q _ low free hn cap (by omega) small hp (by omega) good_count⟩

/-- A uniform bound on the mass of one missing row. The complete-row
hypothesis is included for the same interface as far_start. -/
theorem far_row (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^12 ≤ q) (_many : 10^12*q ≤ (completeRows G q).card)
    (far : 10^5*(2*q-(lowSet G q).card) ≤ q) (i : Fin n) :
    500*u G i ≤ (q:ℤ)^2 := by
  norm_num at hq far
  have small : 500 * (delta G q i + 2) ≤ (q:ℤ) := by
    by_cases hi : i ∈ lowSet G q
    · have loss : delta G q i - 1 ≤ profileS G q :=
        single_le_sum (f := fun j => delta G q j - 1)
          (fun _ hj => sub_nonneg.mpr (low_delta G q hj)) hi
      rw [profileS_eq G q cap] at loss
      omega
    rw [delta,outside_low G q cap (mem_compl.mpr hi)]
    omega
  have mass : (∑ j ∈ G.neighborFinset i, delta G q j) ≤ W G q := by
    rw [← sum_delta]
    exact sum_le_univ_sum_of_nonneg fun j => delta_nonneg cap j
  rw [row G q free (by simpa [pow_two] using hn) i]
  linarith only [mass,hw,mul_le_mul_of_nonneg_left small (Int.natCast_nonneg q)]

#print axioms far_start
#print axioms far_row
end Erdos614.Odd.Cover
