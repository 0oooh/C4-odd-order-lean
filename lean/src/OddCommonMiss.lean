module

public import OddSmallDefs

/-!
# A common missing vertex in the bounded complete-row case

Equation (8) forces the unique miss of a vertex in X to see all high
misses of each of its neighbors. Two high misses suffice to determine
the common vertex.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
variable {i j y z v w : Fin n}

private theorem unique_neighbor (free : Sparse G 2) (ne : i ≠ j)
    (hiv : G.Adj i v) (hjv : G.Adj j v) (hiw : G.Adj i w) (hjw : G.Adj j w) :
    v = w := by
  have h : (G.commonNeighbors i j).toFinset.card ≤ 1 := by
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) free ne
  exact card_le_one.mp h v (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hiv,hjv⟩))
    w (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hiw,hjw⟩))

theorem X_unique (hi : i ∈ X G q) : ∃! v, U G i v = 1 := by
  have total : (∑ x, U G i x) = 1 := ((mem_X G q).mp hi).2
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (by rw [total]; decide :
    (∑ x, U G i x) ≠ 0)
  have hv1 : U G i v = 1 := by
    simp only [U, Matrix.of_apply, Witness.miss] at hv ⊢
    omega
  refine ⟨v, hv1, ?_⟩
  intro a ha
  by_contra ne
  rw [← add_sum_erase _ _ (mem_univ v)] at total
  have le := single_le_sum (f := U G i) (fun x _ => U_nonneg G i x)
    (mem_erase.mpr ⟨ne, mem_univ a⟩)
  rw [ha] at le
  omega

/-- Equation (8) also holds when y is a high vertex. -/
theorem Xy_commute (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hi : i ∈ Xy G q y) (hv : U G i v = 1) (hj : j ∈ highMiss G q y) :
    (∑ x ∈ G.neighborFinset i, U G x j) = 1 ∧ G.Adj j v := by
  obtain ⟨hi,hyi⟩ := mem_filter.mp hi
  obtain ⟨outside,ui⟩ := (mem_X G q).mp hi
  have di := outside_low G q cap (mem_compl.mpr outside)
  obtain ⟨dj,hm⟩ := (mem_filter.mp hj).2
  have comm := commutator G q free i j
  have same : delta G q j = delta G q i := by rw [delta,delta,dj,di]
  rw [Matrix.sub_apply,SimpleGraph.adjMatrix_mul_apply,SimpleGraph.mul_adjMatrix_apply,
    same,sub_self,mul_zero,sub_eq_zero] at comm
  have lo := single_le_sum (f := fun x => U G x j) (fun x _ => U_nonneg G x j)
    ((G.mem_neighborFinset i y).mpr hyi.symm)
  have up : (∑ x ∈ G.neighborFinset j, U G i x) ≤ u G i :=
    sum_le_univ_sum_of_nonneg fun x => U_nonneg G i x
  have pos := U_nonneg G y j
  refine ⟨by omega, ?_⟩
  obtain ⟨a,ha,ha'⟩ := exists_ne_zero_of_sum_ne_zero (by
    omega : (∑ x ∈ G.neighborFinset j, U G i x) ≠ 0)
  have ha1 : U G i a = 1 := by
    simp only [U, Matrix.of_apply, Witness.miss] at ha' ⊢
    omega
  rw [← (X_unique G q hi).unique ha1 hv]
  exact (G.mem_neighborFinset j a).mp ha

theorem Xy_high_subset (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hi : i ∈ Xy G q y) (hv : U G i v = 1) : highMiss G q y ⊆ G.neighborFinset v :=
  fun j hj => (G.mem_neighborFinset v j).mpr (Xy_commute G q free cap hi hv hj).2.symm

theorem Xy_high_cap (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (present : (Xy G q y).Nonempty) : (highMiss G q y).card ≤ q+1 := by
  obtain ⟨i,hi⟩ := present
  obtain ⟨v,hv,-⟩ := X_unique G q (mem_filter.mp hi).1
  have bound := card_le_card (Xy_high_subset G q free cap hi hv)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  exact bound.trans (cap v)

/-- The shared miss is uniquely determined as soon as two high vertices
miss y and one row in X sees y. -/
theorem Xy_common (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (heavy : 2 ≤ (highMiss G q y).card) (present : (Xy G q y).Nonempty) :
    ∃! v, ∀ i ∈ Xy G q y, U G i v = 1 := by
  obtain ⟨i,hi⟩ := present
  have unique := X_unique G q (mem_filter.mp hi).1
  obtain ⟨v,hv,only⟩ := unique
  refine ⟨v, ?_, fun a ha => only a (ha i hi)⟩
  intro j hj
  obtain ⟨w,hw,-⟩ := X_unique G q (mem_filter.mp hj).1
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp heavy
  have e : v = w := unique_neighbor G free ne
    (Xy_commute G q free cap hi hv ha).2 (Xy_commute G q free cap hi hv hb).2
    (Xy_commute G q free cap hj hw ha).2 (Xy_commute G q free cap hj hw hb).2
  rw [e,hw]

/-- The function f from Section 2 is used only on its specified domain. -/
def commonMiss (y : Fin n) : Fin n :=
  if h : ∃ v, ∀ i ∈ Xy G q y, U G i v = 1 then h.choose else y

theorem common_spec (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (heavy : 2 ≤ (highMiss G q y).card) (hi : i ∈ Xy G q y) :
    U G i (commonMiss G q y) = 1 := by
  have ex := (Xy_common G q free cap heavy ⟨i,hi⟩).exists
  rw [commonMiss,dite_eq_left ex]
  exact ex.choose_spec i hi

theorem Xy_subset (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (heavy : 2 ≤ (highMiss G q y).card) :
    Xy G q y ⊆ highMiss G q (commonMiss G q y) := by
  intro i hi
  have di := outside_low G q cap (mem_compl.mpr ((mem_X G q).mp (mem_filter.mp hi).1).1)
  exact mem_filter.mpr ⟨mem_univ _,di,by rw [U_symm,common_spec G q free cap heavy hi]; decide⟩

theorem common_involution (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (heavy : 2 ≤ (highMiss G q y).card) (many : 2 ≤ (Xy G q y).card)
    (present : (Xy G q (commonMiss G q y)).Nonempty) :
    2 ≤ (highMiss G q (commonMiss G q y)).card ∧ commonMiss G q (commonMiss G q y) = y := by
  have sub := Xy_subset G q free cap heavy
  have heavy' := many.trans (card_le_card sub)
  obtain ⟨j,hj⟩ := present
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  have hj' := common_spec G q free cap heavy' hj
  exact ⟨heavy',unique_neighbor G free ne
    (Xy_commute G q free cap hj hj' (sub ha)).2 (Xy_commute G q free cap hj hj' (sub hb)).2
    (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm⟩

/-- The parity identity excludes a fixed point of f at odd q. -/
theorem common_ne (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1) (odd : q%2 = 1)
    (heavy : 2 ≤ (highMiss G q y).card) (present : (Xy G q y).Nonempty) :
    commonMiss G q y ≠ y := by
  obtain ⟨i,hi⟩ := present
  obtain ⟨h,hyi⟩ := mem_filter.mp hi
  obtain ⟨outside,ui⟩ := (mem_X G q).mp h
  have di := outside_low G q cap (mem_compl.mpr outside)
  intro eq
  have hy := common_spec G q free cap heavy hi
  rw [eq] at hy
  have lo : U G i y ≤ exposed G i := single_le_sum (f := U G i) (fun j _ => U_nonneg G i j)
    ((G.mem_neighborFinset i y).mpr hyi.symm)
  have up : exposed G i ≤ u G i := sum_le_univ_sum_of_nonneg fun j => U_nonneg G i j
  have parity := exposed_parity G free i
  omega

/-- A row shared by heavy neighbors identifies their two common misses. -/
theorem common_eq_of_row (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hy : 2 ≤ (highMiss G q y).card) (hz : 2 ≤ (highMiss G q z).card)
    (hiy : i ∈ Xy G q y) (hiz : i ∈ Xy G q z) :
    commonMiss G q y = commonMiss G q z :=
  (X_unique G q (mem_filter.mp hiy).1).unique
    (common_spec G q free cap hy hiy) (common_spec G q free cap hz hiz)

/-- The involution holds throughout the set on which both steps are defined. -/
theorem common_injOn (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {Y : Finset (Fin n)} (dom : ∀ y ∈ Y, 2 ≤ (highMiss G q y).card ∧
      2 ≤ (Xy G q y).card ∧ (Xy G q (commonMiss G q y)).Nonempty) :
    Set.InjOn (commonMiss G q) (Y : Set (Fin n)) := by
  have inv (y) (hy : y ∈ Y) : commonMiss G q (commonMiss G q y) = y := by
    obtain ⟨heavy,many,present⟩ := dom y hy
    exact (common_involution G q free cap heavy many present).2
  intro a ha b hb eq
  exact (inv a ha).symm.trans ((congrArg (commonMiss G q) eq).trans (inv b hb))

/-- If an eligible y shares an X-row with another heavy z, this is z's only X-row. -/
theorem common_partner_one (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hy : 2 ≤ (highMiss G q y).card) (many : 2 ≤ (Xy G q y).card)
    (present : (Xy G q (commonMiss G q y)).Nonempty)
    (hz : 2 ≤ (highMiss G q z).card) (ne : y ≠ z)
    (hiy : i ∈ Xy G q y) (hiz : i ∈ Xy G q z) :
    (Xy G q z).card = 1 := by
  have eq := common_eq_of_row G q free cap hy hz hiy hiz
  have positive : 0 < (Xy G q z).card := card_pos.mpr ⟨i,hiz⟩
  by_contra bad
  have present' : (Xy G q (commonMiss G q z)).Nonempty := eq ▸ present
  have ey := (common_involution G q free cap hy many present).2
  have ez := (common_involution G q free cap hz (by omega) present').2
  exact ne (ey.symm.trans ((congrArg (commonMiss G q) eq).trans ez))

#print axioms common_eq_of_row
#print axioms common_injOn
#print axioms common_partner_one
#print axioms X_unique
#print axioms Xy_commute
#print axioms Xy_high_subset
#print axioms Xy_high_cap
#print axioms Xy_common
#print axioms common_spec
#print axioms Xy_subset
#print axioms common_involution
#print axioms common_ne

end
end Erdos614.Odd.Small
