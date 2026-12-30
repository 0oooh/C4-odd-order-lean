module

public import OddSmallBlocks

/-!
# Sizes and cross-degrees in the second profile

Count the missing incidences between good heavy vertices and all light
vertices of deficiency one. Each light vertex discarded from the block
accounts for at least one fifth of q such incidences.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset
open Erdos614.Odd.Cover (highMiss)
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private theorem mates_total :
    (∑ x ∈ lights G q ∩ ones G q, (mates G q x).card) =
    ∑ y ∈ goodHeavy G q, (partners G q y).card := by
  simp only [mates, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have sub : partners G q y ⊆ lights G q ∩ ones G q := filter_subset _ _
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]

private theorem light_bounds (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (large : q ≤ 100*(heavyOnes G q).card) :
    q ≤ (lights G q ∩ ones G q).card + 10^27 ∧
    (heavyOnes G q).card + (lights G q ∩ ones G q).card ≤ 2*q := by
  obtain ⟨y,hy,_,many,many',ry,_,_⟩ := typical_exists G q free hn cap hw hq small large
  have ample : 10^30 ≤ q := le_trans (by decide) hq
  have present : (Xy G q (commonMiss G q y)).Nonempty := card_pos.mp (by omega)
  constructor
  · have lo := partner_count G q free hn cap hw (by omega) small hy many present
    have sub : partners G q y ⊆ lights G q ∩ ones G q := filter_subset _ _
    have := card_le_card sub
    unfold r at ry
    norm_num at lo ry ⊢
    omega
  · have disj : Disjoint (heavyOnes G q) (lights G q ∩ ones G q) := by
      refine disjoint_left.mpr fun z h hz => ?_
      have := (mem_filter.mp (mem_inter.mp hz).1).2
      have := (mem_filter.mp h).2
      omega
    rw [← card_union_of_disjoint disj]
    refine le_trans (card_le_card ?_) (coverage_costs G q free hn cap hw).2.1
    exact (union_subset (filter_subset _ _) inter_subset_right).trans (filter_subset _ _)

private theorem discarded_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (high : q ≤ (goodHeavy G q).card + 10^33)
    (upper : (lights G q ∩ ones G q).card ≤ q + 10^28) :
    ((lights G q ∩ ones G q) \ lightBlock G q).card ≤ 10^32 := by
  let H := goodHeavy G q
  let T := lights G q ∩ ones G q
  let F := T \ lightBlock G q
  have ample : 10^40 ≤ q := le_trans (by decide) hq
  have cnt : 9*q ≤ 10*H.card := by
    change 9*q ≤ 10*(goodHeavy G q).card
    norm_num at ample high
    omega
  have lower (x) (hx : x ∈ T) :
      (if x ∈ F then (2:ℤ)*q else 0) ≤ 10*((H.card:ℤ) - (mates G q x).card) := by
    have sub : (mates G q x).card ≤ H.card := card_le_card (filter_subset _ _)
    split
    · rename_i h
      have lt : ¬ 7*q ≤ 10*(mates G q x).card :=
        fun ok => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hx,ok⟩)
      omega
    · omega
  have max := sum_le_sum lower
  have subF : F ⊆ T := sdiff_subset
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr subF, sum_const,
    nsmul_eq_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum] at max
  have eq : (∑ x ∈ T, (mates G q x).card) =
      ∑ y ∈ H, (partners G q y).card := mates_total G q
  rw [eq] at max
  have each (y) (hy : y ∈ H) :
      (q:ℤ) ≤ (partners G q y).card + r G q y + 8*(11*10^18) := by
    have bound := block_partners G q free hn cap hw (by omega) small hy
    unfold r
    norm_num at bound ⊢
    omega
  have min := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, ← Nat.cast_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at min
  push_cast at max min
  have sub : H ⊆ lowSet G q := fun _ hy => (mem_filter.mp (heavy_one G q hy)).1
  have rtotal := sum_le_sum_of_subset_of_nonneg (f := r G q) sub
    (fun _ hz _ => r_nonneg G q hz)
  have upp : H.card ≤ 2*q := (card_le_card sub).trans (coverage_costs G q free hn cap hw).2.1
  change T.card ≤ q+10^28 at upper
  change F.card ≤ 10^32
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  zify at small upp upper ⊢
  linarith only [max, min, rtotal, r_bound G q free hn cap hw, small, upp,
    mul_le_mul_of_nonneg_right upper (Int.natCast_nonneg H.card), Int.natCast_nonneg q]

theorem block_sizes (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (large : q ≤ 100*(heavyOnes G q).card) :
    (goodHeavy G q).card ≤ q+10^33 ∧ q ≤ (lightBlock G q).card + 10^36 ∧
    (leftover G q).card ≤ 10^36 ∧ ∀ y ∈ goodHeavy G q,
      6*q ≤ 10*(partners G q y ∩ lightBlock G q).card := by
  obtain ⟨big,near⟩ := second_counts G q free hn cap hw hq small large
  have high := block_count G q free hn cap hw hq small big near
  obtain ⟨low,total⟩ := light_bounds G q free hn cap hw hq small large
  have upper : (lights G q ∩ ones G q).card ≤ q+10^28 := by omega
  have lost := discarded_cost G q free hn cap hw hq small high upper
  have sub : lightBlock G q ⊆ lights G q ∩ ones G q := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  have ample : 10^40 ≤ q := le_trans (by decide) hq
  norm_num at low high lost ample
  refine ⟨?_,?_,?_,?_⟩
  · have sub : goodHeavy G q ⊆ heavyOnes G q := filter_subset _ _
    have := card_le_card sub
    norm_num
    omega
  · norm_num
    omega
  · have sub : goodHeavy G q ∪ lightBlock G q ⊆ lowSet G q :=
      union_subset (fun _ hy => (mem_filter.mp (heavy_one G q hy)).1)
        (fun _ hx => (mem_filter.mp (light_one G q hx)).1)
    rw [leftover, card_sdiff_of_subset sub, card_union_of_disjoint (blocks_disjoint G q)]
    have := (coverage_costs G q free hn cap hw).2.1
    norm_num
    omega
  · intro y hy
    have dense := block_partners_many G q free hn cap hw hq small hy
    have subset : partners G q y \ lightBlock G q ⊆ (lights G q ∩ ones G q) \ lightBlock G q :=
      fun _ hx => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
    have few := (card_le_card subset).trans lost
    have := card_sdiff_add_card_inter (partners G q y) (lightBlock G q)
    omega

#print axioms block_sizes
end Erdos614.Odd.Small
