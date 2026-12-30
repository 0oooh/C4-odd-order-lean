module

public import OddSmallRowsCount
public import OddCommonMiss

/-!
# Covering the neighbors of complete rows

Every row of X that sees a complete row misses a low vertex. A light
low vertex pays for at most one such miss. Equation (8) pays for at most
q+1 at a heavy vertex meeting X. The remaining low vertices have a small
total missing mass by the squared deficiency and row deficit bounds.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def heavyOnes := (ones G q).filter fun y => 2 ≤ (highMiss G q y).card

def absent := (lowSet G q).filter fun y => (Xy G q y).card = 0

theorem coverage_costs (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2) :
    profileR G q + profileE G q ≤ (completeRows G q).card ∧
    (lowSet G q).card ≤ 2*q ∧
    (exceptionalHigh G q).card ≤ 2*(completeRows G q).card := by
  have eq := profile_identity G q free hn cap
  obtain ⟨s,r₀,d,e⟩ := profile_costs G q cap
  have bound : profileR G q + profileE G q ≤ (completeRows G q).card := by
    linarith only [eq,s,d,mul_le_mul_of_nonneg_left hw
      (show (0:ℤ) ≤ q+2 by positivity)]
  have low := profileS_eq G q cap
  have bad := (exceptional_budget G q cap).1
  exact ⟨bound,by omega,by omega⟩

/-- A vertex in X adjacent to a complete row has its miss in L. -/
theorem coverage_miss (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {i : Fin n} (hi : i ∈ X G q) (hc : i ∈ Plane.NC G q) :
    ∃ y ∈ lowSet G q, i ∈ highMiss G q y := by
  obtain ⟨v,hv,adj⟩ := mem_biUnion.mp hc
  obtain ⟨dv,uv⟩ := mem_completeRows_iff.mp hv
  obtain ⟨y,miss,-⟩ := X_unique G q hi
  have low : y ∈ lowSet G q := by
    by_contra out
    have dy := outside_low G q cap (mem_compl.mpr out)
    have zero : U G i y = 0 := zero_row_neighbor G q free uv
      (by rw [delta,delta,dv,dy]) ((G.mem_neighborFinset v i).mp adj)
    omega
  have di := outside_low G q cap (mem_compl.mpr ((mem_X G q).mp hi).1)
  exact ⟨y,low,mem_filter.mpr ⟨mem_univ _,di,by rw [U_symm,miss]; decide⟩⟩

theorem coverage_union (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1) :
    (Plane.NC G q).card ≤ (lowSet G q).card + (exceptionalHigh G q).card +
      ∑ y ∈ lowSet G q, (highMiss G q y).card := by
  have sub : Plane.NC G q ⊆ lowSet G q ∪ exceptionalHigh G q ∪
      (lowSet G q).biUnion (highMiss G q) := by
    intro i hi
    by_cases low : i ∈ lowSet G q
    · exact mem_union_left _ (mem_union_left _ low)
    by_cases one : u G i = 1
    · exact mem_union_right _ (mem_biUnion.mpr (coverage_miss G q free cap
        ((mem_X G q).mpr ⟨low,one⟩) hi))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr low,one⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))

theorem highMiss_le_u (y : Fin n) : ((highMiss G q y).card:ℤ) ≤ u G y := by
  have cost : (∑ i ∈ highMiss G q y, U G y i) ≤ u G y :=
    sum_le_univ_sum_of_nonneg fun i => U_nonneg G y i
  have each (i) (hi : i ∈ highMiss G q y) : U G y i = 1 := by
    have hm := (mem_filter.mp hi).2.2
    simp only [U,Matrix.of_apply,Witness.miss] at hm ⊢
    omega
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,mul_one] at cost
  exact cost

/-- Charge one incidence everywhere and q extra at two classes of low vertices.
Only low vertices with no X-neighbors require their full missing mass. -/
theorem coverage_columns (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) :
    (∑ y ∈ lowSet G q, ((highMiss G q y).card:ℤ)) ≤
      ((lowSet G q).card:ℤ) + (((heavyOnes G q).card:ℤ) + (twos G q).card)*q +
        ∑ y ∈ absent G q, u G y := by
  have each (y) (hy : y ∈ lowSet G q) :
      ((highMiss G q y).card:ℤ) ≤
        1 + (if y ∈ heavyOnes G q then (q:ℤ) else 0) +
        (if y ∈ twos G q then (q:ℤ) else 0) +
        (if (Xy G q y).card = 0 then u G y else 0) := by
    by_cases none : (Xy G q y).card = 0
    · have cost := highMiss_le_u G q y
      rw [ite_eq_left none]
      split_ifs <;> omega
    rw [ite_eq_right none]
    have present := card_pos.mp (Nat.pos_of_ne_zero none)
    have top := Xy_high_cap G q free cap present
    by_cases heavy : 2 ≤ (highMiss G q y).card
    · have lower := low_delta G q hy
      have upper := Xy_delta_le G q free hn cap present
      by_cases two : delta G q y = 2
      · have y2 : y ∈ twos G q := mem_filter.mpr ⟨hy,two⟩
        rw [ite_eq_left y2]
        split <;> omega
      have y1 : y ∈ heavyOnes G q := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hy,by omega⟩,heavy⟩
      rw [ite_eq_left y1]
      split <;> omega
    split_ifs <;> omega
  have sub1 : heavyOnes G q ⊆ lowSet G q := (filter_subset _ _).trans (filter_subset _ _)
  have sub2 : twos G q ⊆ lowSet G q := filter_subset _ _
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub1,
    inter_eq_right.mpr sub2,sum_const,nsmul_eq_mul,mul_one] at total
  rw [add_mul]
  unfold absent
  linarith only [total]

theorem coverage_raw (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2) :
    ((Plane.NC G q).card:ℤ) ≤ (((heavyOnes G q).card:ℤ) + (twos G q).card)*q +
      4*(q:ℤ) + 2*(completeRows G q).card + ∑ y ∈ absent G q, u G y := by
  obtain ⟨_,low,bad⟩ := coverage_costs G q free hn cap hw
  have uni := coverage_union G q free cap
  have columns := coverage_columns G q free hn cap
  zify at uni low bad
  linarith only [uni,columns,low,bad]

#print axioms coverage_costs
#print axioms coverage_miss
#print axioms coverage_union
#print axioms highMiss_le_u
#print axioms coverage_columns
#print axioms coverage_raw

end
end Erdos614.Odd.Small
