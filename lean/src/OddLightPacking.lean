module
public import OddSurvivors

/-!
# Packing from a degree-q center with at most one high miss

The selected set may start one vertex short of q. At most q+1 complete
rows miss it entirely, and deleting any selected vertex costs at most q
additional rows. This argument does not require that P be selected.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private theorem light_coverage (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {x : Fin n} (dx : G.degree x = q) (light : (highMiss G q x).card ≤ 1)
    (D : Finset (Fin n)) :
    (completeRows G q).card ≤
      ((completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y).card +
      (selected G q x \ D).card*q + (q+1) := by
  let S := selected G q x
  let T := (completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y
  let Z := univ.filter fun i => G.degree i = q+1 ∧ hits G S i = 0
  let Y := (S \ D).biUnion fun y => G.neighborFinset y
  have sub : completeRows G q ⊆ T ∪ Y ∪ Z := by
    intro i hi
    by_cases hy : ∃ y ∈ S, G.Adj i y
    · obtain ⟨y,hyS,hiy⟩ := hy
      apply mem_union_left
      by_cases hd : y ∈ D
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,y,hd,hiy⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hyS,hd⟩,
        (G.mem_neighborFinset y i).mpr hiy.symm⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,(mem_completeRows_iff.mp hi).1,?_⟩
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hyS hiy => hy ⟨y,hyS,hiy⟩)
  have yu : Y.card ≤ (S \ D).card*q :=
    card_biUnion_le_card_mul (S \ D) (fun y => G.neighborFinset y) q
      (fun y hy => by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact selected_low G q dx (mem_sdiff.mp hy).1)
  have zu : Z.card ≤ q+1 := uncovered_card G q free cap dx light
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left yu _)) zu))

theorem light_packing (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q : ℤ))
    {x : Fin n} (dx : G.degree x = q) (light : (highMiss G q x).card ≤ 1)
    {h K L : ℕ}
    (budget : (2*(q : ℤ)+1)*sigma G q x + 5*q+2 < ((K : ℤ)+1)*(h+1))
    (hc : (L+K+2)*q ≤ (completeRows G q).card)
    (hd : ∀ a ∈ survivors G q (selected G q x) h,
      ∀ b ∈ survivors G q (selected G q x) h, a ≠ b →
        Disjoint (G.neighborSet a) (G.neighborSet b)) :
    Packing G q (K+1) L (survivors G q (selected G q x) h) := by
  let S := selected G q x
  let D := survivors G q S h
  have hcost := C G q free hn cap dx light hw
  have hK : (S \ D).card ≤ K := by
    have hl := lt_of_le_of_lt ((survivor_loss G q cap S h).trans hcost) budget
    have he := lt_of_mul_lt_mul_right hl (show 0 ≤ (h : ℤ)+1 by positivity)
    unfold D
    omega
  refine ⟨hd, fun _ hy => selected_low G q dx (mem_filter.mp hy).1, ?_, ?_⟩
  · have hs : q ≤ S.card+1 := by
      have he := selected_size G q free hn cap dx
      have h0 : 0 ≤ sigma G q x := sum_nonneg fun y _ => delta_nonneg cap y
      unfold S
      omega
    have hdS : D ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset hdS] at hK
    change q ≤ D.card + (K+1)
    omega
  · by_cases hq : q = 0
    · rw [hq,mul_zero]; exact Nat.zero_le _
    have he := light_coverage G q free cap dx light D
    have hk := Nat.mul_le_mul_right q hK
    rw [add_mul,add_mul] at hc
    change L*q ≤ ((completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y).card
    unfold S at hk
    omega

#print axioms light_packing
end Erdos614.Odd.Cover
