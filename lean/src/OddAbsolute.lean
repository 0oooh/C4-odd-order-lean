module
public import Mathlib

/-!
# Absolute points of the symmetric completion at plane order

Each of the q other neighbors of one absolute point sees an additional
absolute point, distinct for different neighbors. To obtain the first
absolute point one may reduce the incidence matrix modulo a prime dividing q.
-/
@[expose] public section
namespace Erdos614.Odd.Absolute
open Finset
open scoped Classical

/-- Rows of a symmetric incidence matrix with a unique common entry
between every two distinct rows. The diagonal is allowed to be nonzero. -/
structure Rows (n q : ℕ) where
  row : Fin n → Finset (Fin n)
  regular : ∀ i, (row i).card = q+1
  symm : ∀ i j, j ∈ row i ↔ i ∈ row j
  overlap : ∀ i j, j ≠ i → (row i ∩ row j).card = 1

namespace Rows
variable {n q : ℕ} (M : Rows n q)

def loops := univ.filter fun i => i ∈ M.row i

@[simp] theorem mem_loops (i : Fin n) : i ∈ M.loops ↔ i ∈ M.row i := by
  simp [loops]

/-- A nonabsolute point has an even number of absolute neighbors for odd q.
Count the off-diagonal entries in the principal block in symmetric pairs. -/
theorem even_neighbors (odd : q % 2 = 1) (i : Fin n) (hi : i ∉ M.row i) :
    (M.row i ∩ M.loops).card % 2 = 0 := by
  let S := M.row i
  let f (j k : Fin n) : ℕ := if j < k ∧ k ∈ M.row j then 1 else 0
  let z (j : Fin n) : ℕ := if j ∈ M.row j then 1 else 0
  have eq (j : Fin n) (hj : j ∈ S) :
      z j + (∑ k ∈ S, f j k) + (∑ k ∈ S, f k j) = 1 := by
    have ne : j ≠ i := fun e => hi (show i ∈ S by rw [← e]; exact hj)
    have e : (S ∩ M.row j) = S.filter fun k => k ∈ M.row j := by ext; simp
    have one : z j = ∑ k ∈ S, if j = k then z j else 0 := by simp [hj]
    rw [← M.overlap i j ne, ← show S = M.row i from rfl, e, card_filter, one,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h|h|h
    · simp [f,h,h.ne,h.not_gt]
    · subst k; simp [f,z]
    · simp [f,h,h.ne',h.not_gt,M.symm k j]
  have total := sum_congr (s₁ := S) rfl eq
  have di : ∑ j ∈ S, z j = (M.row i ∩ M.loops).card := by
    unfold z
    rw [← card_filter]
    apply congrArg Finset.card
    ext j
    simp [S]
  rw [sum_add_distrib, sum_add_distrib, di,
    sum_comm (s := S) (t := S) (f := fun j k => f k j), sum_const,
    smul_eq_mul, mul_one, show S.card = q+1 from M.regular i] at total
  omega

/-- Any nonempty absolute set contains at least q+1 points when q is odd. -/
theorem absolute_bound (odd : q % 2 = 1) (exists_loop : M.loops.Nonempty) :
    q+1 ≤ M.loops.card := by
  obtain ⟨a, ha⟩ := exists_loop
  have aa := (M.mem_loops a).mp ha
  have extra (i : Fin n) (hi : i ∈ (M.row a).erase a) :
      ∃ b ∈ M.loops.erase a, b ∈ M.row i := by
    obtain ⟨ne, ai⟩ := mem_erase.mp hi
    have ia := (M.symm a i).mp ai
    have ni : i ∉ M.row i := by
      intro ii
      have one := (M.overlap a i ne).le
      exact ne (card_le_one.mp one i (mem_inter.mpr ⟨ai,ii⟩) a (mem_inter.mpr ⟨aa,ia⟩))
    have even := M.even_neighbors odd i ni
    have mem : a ∈ M.row i ∩ M.loops := mem_inter.mpr ⟨ia,ha⟩
    have pos := card_pos.mpr (show (M.row i ∩ M.loops).Nonempty from ⟨a,mem⟩)
    have h : 0 < ((M.row i ∩ M.loops).erase a).card := by
      rw [card_erase_of_mem mem]
      omega
    obtain ⟨b, hb⟩ := card_pos.mp h
    obtain ⟨hne, hm⟩ := mem_erase.mp hb
    exact ⟨b, mem_erase.mpr ⟨hne,(mem_inter.mp hm).2⟩, (mem_inter.mp hm).1⟩
  let _ : Nonempty (Fin n) := ⟨a⟩
  choose! f hf using extra
  have h : ((M.row a).erase a).card ≤ (M.loops.erase a).card := by
    refine card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
    intro i hi j hj eq
    by_contra ne
    have common : a ∈ M.row j ∩ M.row i := mem_inter.mpr
      ⟨(M.symm a j).mp (mem_erase.mp hj).2, (M.symm a i).mp (mem_erase.mp hi).2⟩
    have other : f i ∈ M.row j ∩ M.row i :=
      mem_inter.mpr ⟨by rw [eq]; exact (hf j hj).2, (hf i hi).2⟩
    exact (mem_erase.mp (hf i hi).1).1 (card_le_one.mp (M.overlap j i ne).le (f i) other a common)
  rw [card_erase_of_mem aa, card_erase_of_mem ha, M.regular] at h
  omega

#print axioms Erdos614.Odd.Absolute.Rows.absolute_bound

/-- Reduction modulo a prime divisor of q replaces the spectral argument.
The complementary matrix has square zero, so its trace vanishes. -/
theorem exists_absolute (size : n = q^2+q+1) (hq : 1 < q) :
    M.loops.Nonempty := by
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd hq.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  have zero : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr dvd
  let C : Matrix (Fin n) (Fin n) (ZMod p) :=
    Matrix.of fun i j => if j ∈ M.row i then 0 else 1
  have nil : IsNilpotent C := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    ext i j
    let T := (M.row i ∪ M.row j)ᶜ
    have mult : (C * C) i j = (T.card : ZMod p) := by
      have e (k : Fin n) : C i k * C k j = if k ∈ T then (1 : ZMod p) else 0 := by
        simp only [C, Matrix.of_apply, T, mem_compl, mem_union, M.symm k j]
        by_cases a : k ∈ M.row i <;> by_cases b : k ∈ M.row j <;> simp [a,b]
      rw [Matrix.mul_apply]
      simp_rw [e]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [mult, Matrix.zero_apply]
    have card : T.card = n - (M.row i ∪ M.row j).card := by
      unfold T
      rw [card_compl, Fintype.card_fin]
    by_cases ne : j = i
    · subst j
      rw [union_idempotent, M.regular] at card
      rw [show T.card = q^2 by omega, Nat.cast_pow, zero]
      norm_num
    · have h := card_union_add_card_inter (M.row i) (M.row j)
      rw [M.overlap i j ne, M.regular, M.regular] at h
      have ct : T.card = q*(q-1) := by
        rw [Nat.mul_sub, mul_one, ← pow_two]
        omega
      rw [ct, Nat.cast_mul, zero, zero_mul]
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  by_contra no
  have diag (i : Fin n) : C i i = 1 := by
    have h : i ∉ M.row i := fun hi => no ⟨i,(M.mem_loops i).mpr hi⟩
    simp [C,h]
  simp [Matrix.trace, diag, size, zero] at tr

/-- At plane order the row axioms alone force the required absolute count. -/
theorem plane_absolute_bound (size : n = q^2+q+1) (hq : 1 < q) (odd : q % 2 = 1) :
    q+1 ≤ M.loops.card :=
  M.absolute_bound odd (M.exists_absolute size hq)

#print axioms Erdos614.Odd.Absolute.Rows.plane_absolute_bound

end Rows
end Erdos614.Odd.Absolute
