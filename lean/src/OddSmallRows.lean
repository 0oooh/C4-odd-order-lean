module

public import OddSmallDefs

/-!
# The row deficit count in Section 2

For each low vertex count its neighbors in X, the full-degree vertices
missing exactly one other vertex. The total deficit from q per low
vertex is the sum of the excess low deficiency, the internal incidences
in the low set, and the low incidences of the exceptional high rows.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Partition each neighborhood into ordinary high, exceptional high,
and low vertices. -/
private theorem pieces (y : Fin n) :
    (Xy G q y).card + hits G (exceptionalHigh G q) y + hits G (lowSet G q) y =
      G.degree y := by
  have hs : (Xy G q y).card + hits G (exceptionalHigh G q) y =
      hits G (lowSet G q)ᶜ y := by
    have part := card_filter_add_card_filter_not
      (s := (lowSet G q)ᶜ.filter (G.Adj y)) (fun i => u G i = 1)
    simpa only [Xy,X,hits,exceptionalHigh,filter_filter,and_comm,ne_eq] using part
  rw [hs, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, hits, hits, card_filter, card_filter,
    card_filter, add_comm, sum_add_sum_compl]

/-- Equation (6). The middle sum counts internal low edges twice. -/
theorem r_identity :
    (∑ y ∈ lowSet G q, r G q y) =
      profileS G q + (∑ y ∈ lowSet G q, (hits G (lowSet G q) y : ℤ)) +
        (∑ i ∈ exceptionalHigh G q, (hits G (lowSet G q) i : ℤ)) := by
  have e (y : Fin n) : r G q y = (delta G q y - 1) +
      hits G (lowSet G q) y + hits G (exceptionalHigh G q) y := by
    have := pieces G q y
    unfold r delta
    omega
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, transpose_hits G (lowSet G q) (exceptionalHigh G q)]
  rfl

/-- A count of low neighbors never exceeds their total deficiency. -/
theorem hits_le_weight (cap : ∀ i, G.degree i ≤ q+1) (i : Fin n) :
    (hits G (lowSet G q) i : ℤ) ≤ sigma G q i := by
  have sub : (lowSet G q).filter (G.Adj i) ⊆ G.neighborFinset i := fun j hj =>
    (G.mem_neighborFinset i j).mpr (mem_filter.mp hj).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := delta G q) sub
    (fun j _ _ => delta_nonneg cap j))
  have h := sum_le_sum (s := (lowSet G q).filter (G.Adj i))
    fun j hj => low_delta G q (mem_filter.mp hj).1
  simpa [hits] using h

/-- Exceptional high rows cost at most |C| + 3E low incidences. -/
theorem r_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) :
    (∑ y ∈ lowSet G q, r G q y) ≤
      profileS G q + profileDL G q + (completeRows G q).card + 3*profileE G q := by
  have internal : (∑ y ∈ lowSet G q, (hits G (lowSet G q) y : ℤ)) ≤ profileDL G q :=
    sum_le_sum fun y _ => hits_le_weight G q cap y
  have each (i) (hi : i ∈ exceptionalHigh G q) :
      (hits G (lowSet G q) i : ℤ) ≤ u G i + 1 := by
    have di : delta G q i = 0 := by
      have := outside_low G q cap (mem_filter.mp hi).1
      unfold delta
      omega
    rw [row G q free (by simpa [pow_two] using hn),di,mul_zero]
    have h := hits_le_weight G q cap i
    unfold sigma at h
    omega
  have cost := sum_le_sum each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at cost
  obtain ⟨rows,mass⟩ := exceptional_budget G q cap
  rw [r_identity]
  omega

/-- For a strict failure, (4) absorbs every term of the row cost. -/
theorem r_bound (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2) :
    (∑ y ∈ lowSet G q, r G q y) + 12 ≤ 4*((completeRows G q).card : ℤ) := by
  have cost := r_cost G q free hn cap
  have eq := profile_identity G q free hn cap
  obtain ⟨s,r₀,d,_⟩ := profile_costs G q cap
  linarith only [cost,eq,s,r₀,d,mul_le_mul_of_nonneg_left hw
    (show (0:ℤ) ≤ q+2 by positivity)]

theorem r_nonneg {y : Fin n} (hy : y ∈ lowSet G q) : 0 ≤ r G q y := by
  have := pieces G q y
  have := (mem_lowSet G q).mp hy
  unfold r
  omega

/-- Any family of low vertices losing at least half their X neighbors
has size bounded by a constant depending only on the complete-row ratio. -/
theorem few_half (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    {D : Finset (Fin n)} (low : D ⊆ lowSet G q)
    (few : ∀ y ∈ D, 2*(Xy G q y).card ≤ q) : D.card ≤ 8*B := by
  have base := r_bound G q free hn cap hw
  have step (y) (hy : y ∈ D) : (q:ℤ) ≤ 2*r G q y := by
    have := few y hy
    unfold r
    omega
  have paid := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum] at paid
  have total := sum_le_sum_of_subset_of_nonneg (f := r G q) low
    (fun _ hy _ => r_nonneg G q hy)
  have strict : (D.card:ℤ)*q < 8*((completeRows G q).card : ℤ) := by omega
  have lt : D.card*q < 8*(completeRows G q).card := by exact_mod_cast strict
  have top := lt.trans_le (Nat.mul_le_mul_left 8 small)
  rw [← mul_assoc] at top
  exact (lt_of_mul_lt_mul_right top (Nat.zero_le q)).le

/-- At most 8B low vertices have fewer than two neighbors in X. -/
theorem few_two (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 2 ≤ q) {B : ℕ} (small : (completeRows G q).card ≤ B*q) :
    (lowSet G q).card - ((lowSet G q).filter fun y => 2 ≤ (Xy G q y).card).card ≤ 8*B := by
  have b := few_half G q free hn cap hw small
    (filter_subset (fun y => ¬ 2 ≤ (Xy G q y).card) (lowSet G q))
    (fun y hy => by have := (mem_filter.mp hy).2; omega)
  have := card_filter_add_card_filter_not (s := lowSet G q) (fun y => 2 ≤ (Xy G q y).card)
  omega

/-- The exact signed form of (7). -/
theorem high_mass_identity (cap : ∀ i, G.degree i ≤ q+1) :
    (∑ i ∈ (lowSet G q)ᶜ, u G i) + (completeRows G q).card =
      ((lowSet G q)ᶜ.card:ℤ) + profileE G q := by
  have each (i) (hi : i ∈ (lowSet G q)ᶜ) :
      u G i + (if i ∈ completeRows G q then (1:ℤ) else 0) = 1 + max (u G i - 1) 0 := by
    have := u_nonneg G i
    simp only [mem_completeRows_iff,outside_low G q cap hi,true_and]
    split <;> omega
  have sub : completeRows G q ⊆ (lowSet G q)ᶜ := by
    intro i hi
    simp [(mem_completeRows_iff.mp hi).1]
  have e := sum_congr (s₁ := (lowSet G q)ᶜ) rfl each
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub] at e
  simpa only [sum_const,nsmul_eq_mul,mul_one,profileE] using e

/-- In (7) the total missing mass on high rows is at most q² + q
and at least q² - (B+1)q when there are at most Bq complete rows. -/
theorem high_mass_bounds (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {B : ℕ} (small : (completeRows G q).card ≤ B*q) :
    (q:ℤ)^2 - (B+1:ℤ)*q ≤ ∑ i ∈ (lowSet G q)ᶜ, u G i ∧
      (∑ i ∈ (lowSet G q)ᶜ, u G i) ≤ (q:ℤ)^2+q := by
  have hm := high_mass_identity G q cap
  have he := profile_identity G q free hn cap
  have hl := profileS_eq G q cap
  obtain ⟨s,r₀,d,e⟩ := profile_costs G q cap
  have hc : ((lowSet G q).card:ℤ) + ((lowSet G q)ᶜ.card:ℤ) = (q:ℤ)^2+q := by
    exact_mod_cast (show (lowSet G q).card + (lowSet G q)ᶜ.card = q^2+q by simpa using hn)
  zify at small
  constructor
  · linarith only [hc,hw,hl,s,small,e,hm]
  · linarith only [hc,hm,he,s,r₀,d,Int.natCast_nonneg (lowSet G q).card,
      mul_le_mul_of_nonneg_left hw (show (0:ℤ) ≤ q+2 by positivity)]

#print axioms r_identity
#print axioms hits_le_weight
#print axioms r_cost
#print axioms r_bound
#print axioms r_nonneg
#print axioms few_half
#print axioms few_two
#print axioms high_mass_identity
#print axioms high_mass_bounds
end Erdos614.Odd.Small
