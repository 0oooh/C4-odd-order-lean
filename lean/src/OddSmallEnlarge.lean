module

public import OddSmallDensity

/-!
# Enlargement in the second small-row profile

A commutator sum bounds the number of misses into a nearly full packing.
For a vertex outside the packing, every non-miss uses its own common neighbor.
Charging the common neighbors and applying the codegree bound gives a dichotomy.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def missIn (T : Finset (Fin n)) (w : Fin n) : ℕ :=
  (T.filter fun z => U G w z = 1).card

private theorem missIn_eq (T : Finset (Fin n)) (w : Fin n) :
    (missIn G T w : ℤ) = ∑ z ∈ T, U G w z := by
  rw [missIn,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : U G w z = 1
  · simp [h]
  rw [ite_eq_right h, Nat.cast_zero]
  simp only [U, Matrix.of_apply, Witness.miss] at h ⊢
  omega

theorem delta_near (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (near : 2*q ≤ (ones G q).card+10^29) (v : Fin n) : delta G q v ≤ 10^29 := by
  have sub : (ones G q).erase v ⊆ univ.erase v := erase_subset_erase _ (subset_univ _)
  have le := sum_le_sum_of_subset_of_nonneg (f := delta G q) sub
    (fun i _ _ => delta_nonneg cap i)
  have eq : (∑ i ∈ (ones G q).erase v, delta G q i) = ((ones G q).erase v).card := by
    have each (i) (hi : i ∈ (ones G q).erase v) : delta G q i = 1 :=
      (mem_filter.mp (mem_erase.mp hi).2).2
    rw [sum_congr rfl each,
      sum_const,nsmul_eq_mul,mul_one]
  have total := sum_delta G q
  rw [← add_sum_erase _ _ (mem_univ v)] at total
  by_cases hv : v ∈ ones G q
  · have := card_erase_add_one hv
    omega
  · rw [erase_eq_of_notMem hv] at eq le
    omega

/-- The row error is proportional to its deficiency. -/
theorem miss_budget_weighted (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q) (v : Fin n) :
    (∑ w ∈ G.neighborFinset v, (missIn G T w : ℤ)) ≤ (q:ℤ) + sigma G q v + (10^36+1)*delta G q v := by
  have per (x) (hx : x ∈ T) :
      (∑ w ∈ G.neighborFinset v, U G w x) =
      (∑ z ∈ G.neighborFinset x, U G v z) +
        ((1:ℤ) - (if G.Adj v x then 1 else 0)) * (1-delta G q v) := by
    have h := commutator G q free v x
    rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
      SimpleGraph.adjMatrix_apply, one x hx] at h
    omega
  have hd : (T : Set (Fin n)).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (disj x hx y hy ne)
      ((G.mem_neighborFinset x z).mp hz) ((G.mem_neighborFinset y z).mp hz')
  have le : (∑ x ∈ T, ∑ z ∈ G.neighborFinset x, U G v z) ≤ u G v := by
    rw [← sum_biUnion hd]
    exact sum_le_univ_sum_of_nonneg fun z => U_nonneg G _ _
  have a : (T.filter (G.Adj v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact Set.disjoint_left.mp (disj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne)
      (show v ∈ G.neighborSet x from (mem_filter.mp hx).2.symm) (mem_filter.mp hy).2.symm
  simp_rw [missIn_eq]
  erw [sum_comm (f := fun w z => U G w z)]
  rw [sum_congr rfl per, sum_add_distrib, ← sum_mul, sum_sub_distrib,
    ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  have eq := row G q free (by simpa [pow_two] using hn) v
  change u G v = (q:ℤ) * delta G q v - 1 + sigma G q v at eq
  have diff : (q:ℤ) - ((T.card:ℤ) - (T.filter (G.Adj v)).card) ≤ 10^36+1 := by omega
  have err := mul_le_mul_of_nonneg_right diff (delta_nonneg cap v)
  zify at upper
  linarith only [le,eq,err,upper,Int.natCast_nonneg (T.filter (G.Adj v)).card]

/-- Equation (13), with a uniform error independent of the number of complete rows. -/
theorem miss_budget (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (near : 2*q ≤ (ones G q).card+10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q) (v : Fin n) :
    (∑ w ∈ G.neighborFinset v, (missIn G T w : ℤ)) ≤ (q:ℤ) + sigma G q v + 10^67 := by
  have h := miss_budget_weighted G q free hn cap one disj size upper v
  linarith only [h,delta_near G q cap hw near v]

/-- In a two-step sum only the returning term can be repeated. -/
private theorem sigma_neighbors (free : Sparse G 2)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card+10^29) (w : Fin n) :
    (∑ v ∈ G.neighborFinset w, sigma G q v) ≤ 10^31 * (q:ℤ) := by
  have each (j : Fin n) (_ : j ∈ univ) :
      (∑ v ∈ G.neighborFinset w, if G.Adj v j then delta G q j else 0) ≤
      delta G q j + (if j = w then ((q:ℤ)+1) * delta G q w else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases ne : j = w
    · subst j
      rw [ite_eq_left rfl]
      have hc : (((G.neighborFinset w).filter fun v => G.Adj v w).card:ℤ) ≤ (q:ℤ)+1 := by
        exact_mod_cast (card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree w).le.trans (cap w))
      have nn := delta_nonneg cap w
      exact (mul_le_mul_of_nonneg_right hc nn).trans (le_add_of_nonneg_left nn)
    rw [ite_eq_right ne, add_zero]
    have eq : (G.neighborFinset w).filter (fun v => G.Adj v j) =
        (G.commonNeighbors w j).toFinset := by
      ext v
      simp only [mem_filter,SimpleGraph.mem_neighborFinset,Set.mem_toFinset,
        SimpleGraph.mem_commonNeighbors,G.adj_comm v j]
    rw [eq,Set.toFinset_card]
    have hc : (Fintype.card (G.commonNeighbors w j) : ℤ) ≤ 1 := by
      exact_mod_cast (show Fintype.card (G.commonNeighbors w j) ≤ 1 from
        codegree_bound G (by decide) free (Ne.symm ne))
    exact (mul_le_mul_of_nonneg_right hc (delta_nonneg cap j)).trans (one_mul _).le
  have e (v) : sigma G q v = ∑ j, if G.Adj v j then delta G q j else 0 := by
    rw [sigma, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, sum_delta]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have bd := mul_le_mul_of_nonneg_left (delta_near G q cap hw near w)
    (show 0 ≤ (q:ℤ)+1 by omega)
  zify at hq
  linarith only [bd,hw,hq]

private theorem packed_miss {T : Finset (Fin n)}
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    {z} (hz : z ∈ T) : T.card ≤ missIn G T z + 1 := by
  have sub : T.erase z ⊆ T.filter fun a => U G z a = 1 := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    refine mem_filter.mpr ⟨ha, ?_⟩
    have hn : U G z a ≠ 0 := by
      intro eq
      obtain ⟨v,hv,hv'⟩ := (U_zero_iff ne.symm).mp eq
      exact Set.disjoint_left.mp (disj z hz a ha ne.symm) (show v ∈ G.neighborSet z from hv) hv'
    simp only [U, Matrix.of_apply, Witness.miss] at hn ⊢
    omega
  exact (card_erase_add_one hz).symm.le.trans (Nat.add_le_add_right (card_le_card sub) _)

/-- Each non-miss contributes a separate common neighbor. Its neighborhood
already includes a vertex missing every other member of the packing. -/
private theorem miss_product (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card+10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q)
    {w : Fin n} (out : w ∉ T) :
    ((T.card : ℤ) - missIn G T w) * ((missIn G T w : ℤ) - 10^37) ≤ 4*10^36 * (q:ℤ) := by
  let Y := T.filter fun z => ¬U G w z = 1
  have part : missIn G T w + Y.card = T.card :=
    card_filter_add_card_filter_not (fun z => U G w z = 1)
  have ex (z) (hz : z ∈ Y) : ∃ v, G.Adj w v ∧ G.Adj z v := by
    have ne : w ≠ z := fun he => out (he.symm ▸ (mem_filter.mp hz).1)
    apply (U_zero_iff ne).mp
    have hh := (mem_filter.mp hz).2
    simp only [U,Matrix.of_apply,Witness.miss] at hh ⊢
    omega
  let : Inhabited (Fin n) := ⟨w⟩
  choose! f hwv hzv using ex
  have inj : Set.InjOn f (Y : Set (Fin n)) := by
    intro x hx z hz eq
    by_contra ne
    have aux : f x ∈ G.neighborSet z := by rw [eq]; exact hzv z hz
    exact Set.disjoint_left.mp (disj x (mem_filter.mp hx).1 z (mem_filter.mp hz).1 ne)
      (show f x ∈ G.neighborSet x from hzv x hx) aux
  have sub : Y.image f ⊆ G.neighborFinset w := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact (G.mem_neighborFinset w _).mpr (hwv z hz)
  let cost (v : Fin n) := sigma G q v + (10^36+1) * delta G q v
  have each (z) (hz : z ∈ Y) : (missIn G T w : ℤ) - 10^37 ≤ cost (f z) := by
    unfold cost
    have hzt := (mem_filter.mp hz).1
    have ne : z ≠ w := fun he => out (he ▸ hzt)
    have mt := packed_miss G disj hzt
    have bd := miss_budget_weighted G q free hn cap one disj size upper (f z)
    rw [← add_sum_erase _ _ ((G.mem_neighborFinset (f z) w).mpr (hwv z hz).symm)] at bd
    have le := single_le_sum (f := fun i => (missIn G T i : ℤ)) (fun _ _ => Int.natCast_nonneg _)
      (mem_erase.mpr ⟨ne,(G.mem_neighborFinset (f z) z).mpr (hzv z hz).symm⟩)
    omega
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,← sum_image inj] at sum
  have le := sum_le_sum_of_subset_of_nonneg (f := cost) sub
    (fun i _ _ => add_nonneg (sum_nonneg fun _ _ => delta_nonneg cap _)
      (mul_nonneg (by positivity) (delta_nonneg cap i)))
  rw [show (T.card : ℤ) - missIn G T w = (Y.card : ℤ) by omega]
  refine sum.trans (le.trans ?_)
  unfold cost
  rw [sum_add_distrib, ← mul_sum]
  have ds : (∑ v ∈ G.neighborFinset w, delta G q v) ≤ W G q := by
    rw [← sum_delta]
    exact sum_le_univ_sum_of_nonneg fun v => delta_nonneg cap v
  linarith only [sigma_neighbors G q free cap hw hq near w,ds,hw,Int.natCast_nonneg q]

/-- Below the nine-tenths threshold the number missed is bounded absolutely. -/
theorem miss_small_strong (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card+10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q)
    {w : Fin n} (out : w ∉ T)
    (few : 10*missIn G T w < 9*q) : missIn G T w ≤ 10^39 := by
  have bound := miss_product G q free hn cap hw hq near one disj size upper out
  have e : (q:ℤ) ≤ 20 * ((T.card : ℤ) - missIn G T w) := by omega
  by_contra! big
  have gap : 20 * (4*10^36:ℤ) < (missIn G T w : ℤ) - 10^37 := by omega
  have pos : 0 < (T.card : ℤ) - missIn G T w := by omega
  linarith only [bound, mul_lt_mul_of_pos_left gap pos,
    mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ 4*10^36 by positivity)]

/-- A weaker version matching the absolute constants of the uniform row bound. -/
theorem miss_small (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card+10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q)
    {w : Fin n} (out : w ∉ T)
    (few : 10*missIn G T w < 9*q) : missIn G T w ≤ 10^69 := by
  have := miss_small_strong G q free hn cap hw hq near one disj size upper out few
  omega

/-- Above the threshold only boundedly many packing vertices can be non-misses. -/
theorem miss_large (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card+10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (disj : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q)
    {w : Fin n} (out : w ∉ T)
    (many : 9*q ≤ 10*missIn G T w) : q ≤ missIn G T w + 10^37 := by
  have bound := miss_product G q free hn cap hw hq near one disj size upper out
  have e : (q:ℤ) ≤ 2 * ((missIn G T w : ℤ) - 10^37) := by omega
  have nn : 0 ≤ (T.card : ℤ) - missIn G T w := by
    have le : missIn G T w ≤ T.card := card_filter_le _ _
    omega
  have gap : (T.card : ℤ) - missIn G T w ≤ 2 * (4*10^36) := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ)<q by omega)
    linarith only [bound, mul_le_mul_of_nonneg_left e nn]
  omega

#print axioms delta_near
#print axioms miss_budget_weighted
#print axioms miss_budget
#print axioms miss_small_strong
#print axioms miss_small
#print axioms miss_large

end
end Erdos614.Odd.Small
