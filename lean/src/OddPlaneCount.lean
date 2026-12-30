module
public import OddLinear

/-!
# Charging exceptional high rows at plane order

A high row of missing weight at least two is paid for by its excess.
If the weight is one, either many neighbors are outside R, or the
missing high partner has weight at least q/8. Each such partner costs
at most two units beyond its excess, including the partner itself.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def denseOutside := univ.filter fun i => 3*q ≤ 4*(G.neighborFinset i ∩ (R G q)ᶜ).card

theorem thin_charge (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (hw : W G q ≤ (q:ℤ)-1) (hc : 4194304 * (C G q).card ≤ n) :
    ((X G q).card:ℤ) ≤ profileE G q + 16 + (denseOutside G q).card := by
  let T := (H G q).filter fun i => (q:ℤ) ≤ 8*u G i
  let A := (H G q \ T).filter fun i => 2 ≤ u G i
  let B := fun j => insert j (univ.filter fun i => U G i j = 1)
  let e := fun i => max (u G i - 1) 0
  have sm := sparse_deficiency G q hf hn cap hq (by omega) hc
  have hT : T.card ≤ 8 := heavy_bound G q hf hn cap (by omega) (by omega) sm
  have split : profileE G q = (∑ i ∈ H G q \ T, e i) + ∑ i ∈ T, e i := by
    have high : H G q = (lowSet G q)ᶜ := by
      ext i
      have := cap i
      simp only [mem_H,mem_compl,mem_lowSet]
      omega
    have sub : T ⊆ H G q := filter_subset _ _
    rw [sum_sdiff sub,profileE,← high]
  have hA : (A.card:ℤ) ≤ ∑ i ∈ H G q \ T, e i := by
    have paid (i) (hi : i ∈ A) : (1:ℤ) ≤ e i := by
      have := (mem_filter.mp hi).2
      unfold e
      omega
    have sub : A ⊆ H G q \ T := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := e) sub ?_)
    · simpa using sum_le_sum paid
    · exact fun _ _ _ => le_max_right _ _
  have hB : ((T.biUnion B).card:ℤ) ≤ (∑ i ∈ T, e i) + 2*T.card := by
    have each (j) (_hj : j ∈ T) : ((B j).card:ℤ) ≤ e j + 2 := by
      have wt : ((univ.filter fun i => U G i j = 1).card:ℤ) ≤ u G j := by
        rw [card_filter,Nat.cast_sum]
        refine sum_le_sum fun i _ => ?_
        rw [U_symm G j i]
        have := U_nonneg G i j
        split <;> omega
      have size := card_insert_le j (univ.filter fun i => U G i j = 1)
      unfold B e
      omega
    have bd : (T.biUnion B).card ≤ ∑ i ∈ T, (B i).card := card_biUnion_le
    zify at bd
    have cost := sum_le_sum each
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at cost
    omega
  have sub : X G q ⊆ A ∪ T.biUnion B ∪ denseOutside G q := by
    intro i hi
    obtain ⟨ih,ir⟩ := mem_sdiff.mp hi
    by_cases it : i ∈ T
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,it,mem_insert_self _ _⟩))
    by_cases big : 2 ≤ u G i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨ih,it⟩,big⟩))
    have counter : ¬ ∀ j ∈ H G q, U G i j = 0 :=
      fun h => ir ((mem_R G q).mpr ⟨ih,h⟩)
    push Not at counter
    obtain ⟨j,jh,ne⟩ := counter
    have miss : U G i j = 1 := by
      simp only [U,Matrix.of_apply,Witness.miss] at ne ⊢
      omega
    by_cases jt : j ∈ T
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨j,jt,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,miss⟩)⟩))
    have jl : 8*u G j < q := lt_of_not_ge fun h => jt (mem_filter.mpr ⟨jh,h⟩)
    have bound := pair_weight_strict G q hf hn cap ih jh miss
    have total : (G.neighborFinset i ∩ (R G q)ᶜ).card +
        (G.neighborFinset i ∩ R G q).card = q+1 := by
      rw [show G.neighborFinset i ∩ (R G q)ᶜ = G.neighborFinset i \ R G q by ext; simp,
        card_sdiff_add_card_inter,SimpleGraph.card_neighborFinset_eq_degree,(mem_H G q).mp ih]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have top := (card_le_card sub).trans (card_union_le _ _)
  have mid := card_union_le A (T.biUnion B)
  omega

#print axioms thin_charge

end
end Erdos614.Odd.Plane
