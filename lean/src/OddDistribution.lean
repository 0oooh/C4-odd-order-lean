module
public import OddSupports
public import OddProfile

/-!
# Finite estimates for the complement of the good high rows

The dense case follows from the support inequality. In the other
case the high-row budget implies a pointwise deficiency bound.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem low_size (cap : ∀ i, G.degree i ≤ q+1) :
    ((L G q).card : ℤ) ≤ W G q := by
  have a := sum_le_sum (s := L G q) (fun i hi => low_delta G q hi)
  rw [sum_low_delta G q cap] at a
  simpa using a

theorem split_plane (cap : ∀ i, G.degree i ≤ q+1) :
    (L G q).card + (H G q).card = n ∧
      (R G q)ᶜ.card = (L G q).card + (X G q).card := by
  have e : H G q = (L G q)ᶜ := by
    ext i
    have := cap i
    simp only [L, mem_H, mem_compl, mem_lowSet]
    omega
  have l : (L G q).card + (H G q).card = n := by rw [e]; simp
  have p : R G q ⊆ H G q := filter_subset _ _
  have hx := card_sdiff_add_card_eq_card p
  have h : (R G q)ᶜ.card + (R G q).card = n := by simp
  unfold X
  omega

theorem high_mass (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {i : Fin n} (hi : i ∈ H G q) :
    u G i ≤ W G q := by
  have de : delta G q i = 0 := by
    have := (mem_H G q).mp hi
    unfold delta
    omega
  rw [plane_row G q hf hn,de,mul_zero,zero_add,← sum_delta G q]
  exact sum_le_univ_sum_of_nonneg fun j => delta_nonneg cap j

/-- Finite substitute for the small-C branch of the variance argument. -/
theorem sparse_deficiency (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ))
    (hc : 4194304 * (C G q).card ≤ n) (i : Fin n) :
    1024 * delta G q i ≤ (q : ℤ) := by
  obtain ⟨hl,hu⟩ := high_budget G q hf hn cap
  have l := low_size G q cap
  have h : ((L G q).card : ℤ) + (H G q).card = (q:ℤ)^2+q+1 := by
    exact_mod_cast (split_plane G q cap).1.trans hn
  have c : 4194304*((C G q).card:ℤ) ≤ (q:ℤ)^2+q+1 := by exact_mod_cast hc.trans_eq hn
  have qs : 33554432 ≤ (q:ℤ) := by exact_mod_cast hq
  have one := single_le_sum (s := univ) (f := fun j => delta G q j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have bound : 1048576 * delta G q i ^ 2 ≤ (q:ℤ)^2 := by
    linarith only [hl,hu,l,h,c,qs,one,hw,
      mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left qs (Int.natCast_nonneg q)]
  by_contra! bad
  have le := mul_self_lt_mul_self (Int.natCast_nonneg q) bad
  linarith only [bound,le]

/-- An indicator version of the second moment bound, valid for arbitrary
subsets of vertices, including the complement of R. -/
theorem frequency (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (S : Finset (Fin n)) (k : ℕ) :
    (univ.filter fun i => q ≤ k*(G.neighborFinset i ∩ S).card).card * q^2 ≤
      k^2 * (S.card^2 + (q+1)*S.card) := by
  let w (i : Fin n) : ℕ := if i ∈ S then 1 else 0
  have h := weighted_rows G (d := q+1) w
    (fun _ _ ne => codegree_bound G (by decide) hf ne) (fun i _ => cap i)
  have c (T : Finset (Fin n)) : ∑ i ∈ T, w i = (T ∩ S).card := by
    simp only [w, ← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
  have sq (i : Fin n) : w i ^ 2 = w i := by unfold w; split <;> simp
  simp_rw [sq,c,univ_inter] at h
  let T := univ.filter fun i => q ≤ k*(G.neighborFinset i ∩ S).card
  have lo : T.card * q^2 ≤ ∑ i ∈ T, k^2*(G.neighborFinset i ∩ S).card^2 := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (mem_filter.mp hi).2 2
  rw [← mul_sum] at lo
  exact lo.trans (Nat.mul_le_mul_left (k^2)
    ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans h))
#print axioms low_size
#print axioms sparse_deficiency
#print axioms frequency
end

end Erdos614.Odd.Plane
