module

public import OddSmallRows

/-!
# Low endpoints on the rows of X

The deficiency sum seen from a row of X is two. At an endpoint of
deficiency one each incident row therefore has a distinct second
endpoint of deficiency one. This gives a finite form of the first
profile estimate in Section 2.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

noncomputable def ones := (lowSet G q).filter fun y => delta G q y = 1
noncomputable def twos := (lowSet G q).filter fun y => delta G q y = 2

theorem X_total (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {i : Fin n} (hi : i ∈ X G q) :
    G.degree i = q+1 ∧ (∑ z ∈ G.neighborFinset i, delta G q z) = 2 := by
  obtain ⟨out,ui⟩ := (mem_X G q).mp hi
  have di := outside_low G q cap (mem_compl.mpr out)
  have e := row G q free (by simpa [pow_two] using hn) i
  have zero : delta G q i = 0 := by unfold delta; omega
  rw [zero,mul_zero] at e
  exact ⟨di,by omega⟩

theorem Xy_delta_le (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {y : Fin n} (hy : (Xy G q y).Nonempty) :
    delta G q y ≤ 2 := by
  obtain ⟨i,hi⟩ := hy
  obtain ⟨xi,hyi⟩ := mem_filter.mp hi
  have e := (X_total G q free hn cap xi).2
  rw [← e]
  exact single_le_sum (f := delta G q) (fun j _ => delta_nonneg cap j)
    ((G.mem_neighborFinset i y).mpr hyi.symm)

theorem single_of_two (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {y i : Fin n} (hy : y ∈ twos G q)
    (hi : i ∈ Xy G q y) : Witness.Single G q i y := by
  obtain ⟨xi,hyi⟩ := mem_filter.mp hi
  obtain ⟨di,e⟩ := X_total G q free hn cap xi
  rw [← add_sum_erase _ _ ((G.mem_neighborFinset i y).mpr hyi.symm),
    (mem_filter.mp hy).2] at e
  refine ⟨di,hyi.symm,?_⟩
  intro z hz
  have le := single_le_sum (f := delta G q) (fun j _ => delta_nonneg cap j) hz
  have zero : delta G q z = 0 := by have := delta_nonneg cap z; omega
  unfold delta at zero
  omega

theorem twin_of_one (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {y i : Fin n} (hy : y ∈ ones G q)
    (hi : i ∈ Xy G q y) : ∃ z ∈ ones G q, Twin G q i y z := by
  obtain ⟨xi,hyi⟩ := mem_filter.mp hi
  obtain ⟨di,e⟩ := X_total G q free hn cap xi
  have dy := (mem_filter.mp hy).2
  rw [← add_sum_erase _ _ ((G.mem_neighborFinset i y).mpr hyi.symm),dy] at e
  have h : (∑ j ∈ (G.neighborFinset i).erase y, delta G q j) = 1 := by omega
  obtain ⟨z,hz,nz⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h]; decide :
    (∑ j ∈ (G.neighborFinset i).erase y, delta G q j) ≠ 0)
  have le := single_le_sum (f := delta G q) (fun j _ => delta_nonneg cap j) hz
  have dz : delta G q z = 1 := by have := delta_nonneg cap z; omega
  rw [← add_sum_erase _ _ hz,dz] at h
  obtain ⟨ne,adj⟩ := mem_erase.mp hz
  have degy : G.degree y = q := by unfold delta at dy; omega
  have degz : G.degree z = q := by unfold delta at dz; omega
  refine ⟨z,mem_filter.mpr ⟨(mem_lowSet G q).mpr degz.le,dz⟩,di,hyi.symm,
    (G.mem_neighborFinset i z).mp adj,ne.symm,degy,degz,?_⟩
  intro a ha nay naz
  have hm : a ∈ ((G.neighborFinset i).erase y).erase z :=
    mem_erase.mpr ⟨naz,mem_erase.mpr ⟨nay,(G.mem_neighborFinset i a).mpr ha⟩⟩
  have bound := single_le_sum (f := delta G q) (fun j _ => delta_nonneg cap j) hm
  have zero : delta G q a = 0 := by have := delta_nonneg cap a; omega
  unfold delta at zero
  omega

/-- A different second endpoint for every incident row. -/
theorem Xy_one_bound (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {y : Fin n} (hy : y ∈ ones G q) :
    (Xy G q y).card + 1 ≤ (ones G q).card := by
  let F := fun z => (G.commonNeighbors y z).toFinset
  have sub : Xy G q y ⊆ ((ones G q).erase y).biUnion F := by
    intro i hi
    obtain ⟨z,hz,h⟩ := twin_of_one G q free hn cap hy hi
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨h.ne.symm,hz⟩,Set.mem_toFinset.mpr
      (G.mem_commonNeighbors.mpr ⟨h.left.symm,h.right.symm⟩)⟩
  have bound := card_biUnion_le_card_mul ((ones G q).erase y) F 1 (fun z hz => by
    unfold F
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) free (mem_erase.mp hz).1.symm)
  have he := card_erase_add_one hy
  have := (card_le_card sub).trans bound
  omega

theorem ones_twos_mass (cap : ∀ i, G.degree i ≤ q+1) :
    ((ones G q).card:ℤ) + 2*(twos G q).card ≤ W G q := by
  have each (y) (hy : y ∈ lowSet G q) :
      (if delta G q y = 1 then (1:ℤ) else 0) +
      (if delta G q y = 2 then (2:ℤ) else 0) ≤ delta G q y := by
    have := low_delta G q hy
    split_ifs <;> omega
  have h := sum_le_sum each
  rw [sum_low_delta G q cap,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm _ (2:ℤ)] at h
  exact h

/-- Once the number of ones is at most two thirds of q, each one
contributes at least q/3 to the row deficit. -/
theorem few_ones (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    (few : 3*(ones G q).card ≤ 2*q) :
    (ones G q).card ≤ 12*B := by
  have cost := r_bound G q free hn cap hw
  have step (y) (hy : y ∈ ones G q) : (q:ℤ) ≤ 3*r G q y := by
    have := Xy_one_bound G q free hn cap hy
    unfold r
    omega
  have paid := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum] at paid
  have sub : ones G q ⊆ lowSet G q := filter_subset _ _
  have total := sum_le_sum_of_subset_of_nonneg (f := r G q) sub
    (fun _ hy _ => r_nonneg G q hy)
  have strict : ((ones G q).card:ℤ)*q < 12*((completeRows G q).card : ℤ) := by omega
  have lt : (ones G q).card*q < 12*(completeRows G q).card := by exact_mod_cast strict
  have top := lt.trans_le (Nat.mul_le_mul_left 12 small)
  rw [← mul_assoc] at top
  exact (lt_of_mul_lt_mul_right top (Nat.zero_le q)).le

/-- The first profile count, with an explicit threshold for c. -/
theorem first_ones (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    (many : 2*q ≤ 3*(twos G q).card) :
    (ones G q).card ≤ 12*B := by
  have h := ones_twos_mass G q cap
  exact few_ones G q free hn cap hw small (by omega)

#print axioms X_total
#print axioms Xy_delta_le
#print axioms single_of_two
#print axioms twin_of_one
#print axioms Xy_one_bound
#print axioms ones_twos_mass
#print axioms few_ones
#print axioms first_ones
end Erdos614.Odd.Small
