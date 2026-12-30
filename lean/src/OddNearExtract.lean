module
public import OddNearMass
public import OddNearRows
public import OddNearHits
public import OddNearCost
public import OddNearTransfer

/-!
# Extraction under a fixed separation of the low count from 2q

The lower bound on the complete rows is linear in q. No proportional
lower bound on |P| is required.
-/
@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem p_weight (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (S : Finset (Fin n)) :
    (∑ x ∈ P G q, sigma G q x) ≤
      (∑ i ∈ (lowSet G q \ (S.filter fun y => delta G q y = 2)), delta G q i) +
      2*((hitTwo G q).card : ℤ) := by
  let N := (P G q).biUnion (fun x => G.neighborFinset x)
  let T := lowSet G q \ (S.filter fun y => delta G q y = 2)
  have hd : (P G q : Set (Fin n)).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (P_disjoint free hn cap x hx y hy hne)
      ((G.mem_neighborFinset x z).mp hz) ((G.mem_neighborFinset y z).mp hz')
  simp only [sigma, ← sum_biUnion hd]
  have trim : (∑ i ∈ N ∩ lowSet G q, delta G q i) = ∑ i ∈ N, delta G q i := by
    refine sum_subset inter_subset_left ?_
    intro i hi hr
    have hout : i ∈ (lowSet G q)ᶜ := mem_compl.mpr fun hl => hr (mem_inter.mpr ⟨hi,hl⟩)
    rw [delta, outside_low G q cap hout]
    omega
  have sub : N ∩ lowSet G q ⊆ T ∪ hitTwo G q := by
    intro i hi
    obtain ⟨hiN,hiL⟩ := mem_inter.mp hi
    by_cases h : i ∈ S.filter fun y => delta G q y = 2
    · obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hiN
      exact mem_union_right _ (mem_filter.mpr ⟨hiL,(mem_filter.mp h).2,
        x,hx,(G.mem_neighborFinset x i).mp hi'⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hiL,h⟩)
  have union : (∑ i ∈ T ∪ hitTwo G q, delta G q i) + (∑ i ∈ T ∩ hitTwo G q, delta G q i) =
      (∑ i ∈ T, delta G q i) + (∑ i ∈ hitTwo G q, delta G q i) := sum_union_inter
  have pos : 0 ≤ ∑ i ∈ T ∩ hitTwo G q, delta G q i :=
    sum_nonneg fun i _ => delta_nonneg cap i
  have exact2 : (∑ i ∈ hitTwo G q, delta G q i) = 2*((hitTwo G q).card : ℤ) := by
    rw [sum_congr (s₁ := hitTwo G q) rfl (fun i hi => show delta G q i = 2 from
      (mem_filter.mp hi).2.1), sum_const, nsmul_eq_mul, mul_comm]
  rw [← trim]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => delta_nonneg cap i)) ?_
  rw [exact2] at union
  change _ ≤ (∑ i ∈ T, delta G q i) + _
  omega

theorem near_center (free : Sparse G 2) (hn : n = q^2+q) (hq : 0 < q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {t : ℕ} (ht : 1 ≤ t)
    (hp : nearThreshold t ≤ (P G q).card)
    (few : t*(lowSet G q).card + q ≤ 2*t*q) :
    ∃ x ∈ P G q, (lowSet G q \ selected G q x).card + 2*(q/(2*t)) ≤ q ∧
      (2*(q:ℤ)+1)*sigma G q x + 5*q+2 <
        ((nearCost t:ℤ)+1)*((q/(2*t) : ℕ)+1 : ℤ) := by
  have pp : 0 < nearThreshold t := by unfold nearThreshold; positivity
  obtain ⟨x,hx,hmin⟩ := exists_min_image (P G q) (sigma G q) (card_pos.mp (pp.trans_le hp))
  let S := selected G q x
  let h := q/(2*t)
  have dx := P_degree free hn cap hx
  have sub : S ⊆ lowSet G q := fun _ hi => (mem_lowSet G q).mpr (selected_low G q dx hi)
  have nn : 0 ≤ sigma G q x := sum_nonneg fun i _ => delta_nonneg cap i
  have zero : (highMiss G q x).card = 0 := by
    rw [card_eq_zero]
    exact filter_eq_empty_iff.mpr fun i _ hi => hi.2 (P_no_high_miss free hx hi.1)
  have size : q ≤ S.card := by
    have := selected_size G q free hn cap dx
    unfold S
    omega
  have room : (lowSet G q \ S).card + 2*h ≤ q := by
    have e : (lowSet G q).card + 2*h ≤ 2*q := by
      apply le_of_mul_le_mul_left _ ht
      unfold h
      have hd := Nat.div_add_mod q (2*t)
      linarith only [few,hd,Nat.zero_le (q % (2*t))]
    have := card_le_card sub
    rw [card_sdiff_of_subset sub]
    omega
  have a : (q:ℤ) ≤ (t:ℤ)*(2*(q:ℤ)-(lowSet G q).card) := by
    zify at few
    linarith only [few]
  have outside := outside_two G q free hn cap hw sub size room
  have Bsum := C G q free hn cap dx (by omega) (by omega)
  have cost := (survivor_loss G q cap S h).trans Bsum
  have count : ((lowSet G q \ (S.filter fun y => delta G q y = 2)).card : ℤ) ≤
      4 * (((P G q).card : ℤ) + (S \ survivors G q S h).card) := by
    refine le_trans ?_ outside
    have r := sum_le_sum (s := lowSet G q \ S.filter fun y => delta G q y = 2)
      fun i hi => low_delta G q (mem_sdiff.mp hi).1
    simpa using r
  have rows := clean_two_mass G q free hn cap hw sub size
  have hits := hit_two_bound G q free hn cap (cleanTwo G q) (fun _ hi => (mem_filter.mp hi).2)
  have damage := (hits.trans rows).trans
    (add_le_add Bsum (mul_le_mul_of_nonneg_left count (Int.natCast_nonneg q)))
  have hpm : ((P G q).card:ℤ) * sigma G q x ≤ ∑ z ∈ P G q, sigma G q z := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun z hz => hmin z hz
  have mass := (hpm.trans (p_weight G q free hn cap S)).trans (add_le_add outside le_rfl)
  exact ⟨x,hx,room,bounded_sigma ht hq nn hp a cost damage mass⟩

theorem near_packing (free : Sparse G 2) (hn : n = q^2+q) (hq : 0 < q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {t K A : ℕ} (ht : 1 ≤ t) (hk : nearCost t ≤ K)
    (few : t*(lowSet G q).card + q ≤ 2*t*q)
    (enough : (A+K)*q ≤ (completeRows G q).card) :
    ∃ D, Packing G q K A D := by
  have hp : nearThreshold t ≤ (P G q).card := by
    apply le_trans ((threshold_cost t).trans hk)
    have h := le_of_mul_le_mul_right (enough.trans (completeRows_le free hn cap)) hq
    omega
  obtain ⟨x,hx,room,budget⟩ := near_center G q free hn hq cap hw ht hp few
  have h : ((nearCost t:ℤ)+1) ≤ (K:ℤ)+1 := by omega
  exact ⟨_,selected_packing G q free hn cap (by omega) hx room
    (budget.trans_le (mul_le_mul_of_nonneg_right h (by positivity))) enough⟩

#print axioms p_weight
#print axioms near_center
#print axioms near_packing
end Erdos614.Odd.Cover
