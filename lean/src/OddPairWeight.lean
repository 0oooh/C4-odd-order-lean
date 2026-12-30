module

public import OddSupports

/-!
# The weight of a missing pair at plane order

For a missing pair h,j of high vertices, every R-neighbor of h misses
some low neighbor of j. Summing over those low neighbors and separating
the repeated contribution from j gives inequality (4) in Section 4.1.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem high_delta {i : Fin n} (hi : i ∈ H G q) : delta G q i = 0 := by
  rw [mem_H] at hi
  unfold delta
  omega

theorem high_row (hf : Sparse G 2) (hn : n = q^2+q+1)
    {i : Fin n} (hi : i ∈ H G q) :
    u G i = ∑ t ∈ G.neighborFinset i, delta G q t := by
  rw [plane_row G q hf hn, high_delta G q hi, mul_zero, zero_add]

theorem low_degree_le (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {i : Fin n} (hi : i ∈ H G q) :
    ((G.neighborFinset i ∩ L G q).card : ℤ) ≤ u G i := by
  rw [high_row G q hf hn hi]
  have h := sum_le_sum_of_subset_of_nonneg
    (f := delta G q) (show G.neighborFinset i ∩ L G q ⊆ G.neighborFinset i from inter_subset_left)
    (fun j _ _ => delta_nonneg cap j)
  apply le_trans _ h
  rw [show ((G.neighborFinset i ∩ L G q).card : ℤ) =
      ∑ _j ∈ G.neighborFinset i ∩ L G q, (1:ℤ) by simp]
  refine sum_le_sum fun j hj => ?_
  have hd := (mem_filter.mp (mem_inter.mp hj).2).2
  unfold delta
  omega

/-- The first commutation in the proof of (4). -/
theorem missing_at_support (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {h j i : Fin n} (hj : j ∈ H G q) (miss : U G h j = 1)
    (hi : i ∈ G.neighborFinset h ∩ R G q) :
    1 ≤ ∑ w ∈ G.neighborFinset j ∩ L G q, U G i w := by
  obtain ⟨hh,hr⟩ := mem_inter.mp hi
  obtain ⟨hfull,hzero⟩ := (mem_R G q).mp hr
  have hv : h ∈ G.neighborFinset i :=
    (G.mem_neighborFinset i h).mpr ((G.mem_neighborFinset h i).mp hh).symm
  have h1 := single_le_sum (f := fun v => U G v j) (fun _ _ => U_nonneg G _ _) hv
  rw [miss] at h1
  have hc := commutator G q hf i j
  rw [Matrix.sub_apply,SimpleGraph.adjMatrix_mul_apply,SimpleGraph.mul_adjMatrix_apply,
    high_delta G q hj,high_delta G q hfull,sub_self,mul_zero,sub_eq_zero] at hc
  rw [hc] at h1
  refine h1.trans_eq (sum_subset inter_subset_left ?_).symm
  intro w hw hwl
  have low : ¬ G.degree w ≤ q := fun h =>
    hwl (mem_inter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  exact hzero w ((mem_H G q).mpr (by have := cap w; omega))

/-- Each column of the second commutation costs at most its deficiency. -/
theorem column_cost (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {h : Fin n} (hh : h ∈ H G q) (w : Fin n) :
    (∑ i ∈ G.neighborFinset h ∩ R G q, U G i w) ≤
      delta G q w + ∑ t ∈ G.neighborFinset w, U G h t := by
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun i _ _ => U_nonneg G i w)).trans ?_
  have hc := commutator G q hf h w
  rw [Matrix.sub_apply,SimpleGraph.adjMatrix_mul_apply,SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply,high_delta G q hh,sub_zero] at hc
  have hw := delta_nonneg cap w
  split at hc <;> simp only [sub_self,zero_mul,sub_zero,one_mul] at hc <;> omega

/-- Off j, at most one neighbor of j contributes to any fixed column t. -/
theorem missing_walks (hf : Sparse G 2) {h j : Fin n} (miss : U G h j = 1)
    {T : Finset (Fin n)} (ht : T ⊆ G.neighborFinset j) :
    (∑ w ∈ T, ∑ t ∈ G.neighborFinset w, U G h t) + 1 ≤ (T.card : ℤ) + u G h := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  have he (t : Fin n) (ne : t ≠ j) :
      (∑ w ∈ T, if G.Adj w t then U G h t else 0) ≤ U G h t := by
    have sub : (T.filter fun w => G.Adj w t) ⊆ (G.commonNeighbors t j).toFinset := by
      intro w hw
      obtain ⟨hw,hwt⟩ := mem_filter.mp hw
      exact Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr
        ⟨hwt.symm,(G.mem_neighborFinset j w).mp (ht hw)⟩)
    have hc := card_le_card sub
    rw [Set.toFinset_card] at hc
    have hb : (T.filter fun w => G.Adj w t).card ≤ 1 :=
      hc.trans (codegree_bound G (by decide) hf ne)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show ((T.filter fun w => G.Adj w t).card:ℤ) ≤ 1 by
      exact_mod_cast hb) (U_nonneg G h t)).trans (one_mul _).le
  have hdiag : (∑ w ∈ T, if G.Adj w j then U G h j else 0) = (T.card : ℤ) := by
    have e (w : Fin n) (hw : w ∈ T) : (if G.Adj w j then U G h j else 0) = (1:ℤ) :=
      (ite_eq_left ((G.mem_neighborFinset j w).mp (ht hw)).symm).trans miss
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one]
  unfold u
  rw [← add_sum_erase _ _ (mem_univ j),hdiag,← add_sum_erase _ (U G h) (mem_univ j),miss]
  have hb := sum_le_sum (s := univ.erase j) (fun t ht' => he t (mem_erase.mp ht').1)
  omega

theorem pair_weight_strict (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {h j : Fin n} (hh : h ∈ H G q)
    (hj : j ∈ H G q) (miss : U G h j = 1) :
    ((G.neighborFinset h ∩ R G q).card : ℤ) + 1 ≤ 2*u G j + u G h := by
  let T := G.neighborFinset j ∩ L G q
  let S := G.neighborFinset h ∩ R G q
  have first : (S.card:ℤ) ≤ ∑ w ∈ T, ∑ i ∈ S, U G i w := by
    rw [sum_comm,show (S.card:ℤ) = ∑ _i ∈ S, (1:ℤ) by simp]
    exact sum_le_sum fun _ hi => missing_at_support G q hf cap hj miss hi
  have second := sum_le_sum (s := T) (fun w _ => column_cost G q hf cap hh w)
  rw [sum_add_distrib] at second
  have sr : T ⊆ G.neighborFinset j := inter_subset_left
  have walk := missing_walks G hf miss sr
  have size : (T.card : ℤ) ≤ u G j := low_degree_le G q hf hn cap hj
  have weight : (∑ w ∈ T, delta G q w) ≤ u G j := by
    rw [high_row G q hf hn hj]
    exact sum_le_sum_of_subset_of_nonneg sr fun _ _ _ => delta_nonneg cap _
  change (S.card:ℤ) + 1 ≤ 2*u G j + u G h
  linarith only [first, second, walk, size, weight]

theorem pair_weight (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {h j : Fin n} (hh : h ∈ H G q)
    (hj : j ∈ H G q) (miss : U G h j = 1) :
    ((G.neighborFinset h ∩ R G q).card : ℤ) ≤ 2*u G j + u G h := by
  have := pair_weight_strict G q hf hn cap hh hj miss
  omega

#print axioms high_row
#print axioms low_degree_le
#print axioms missing_at_support
#print axioms column_cost
#print axioms missing_walks
#print axioms pair_weight_strict
#print axioms pair_weight
end
end Erdos614.Odd.Plane
