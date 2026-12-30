module

public import OddSmallCoverage

/-!
# The cost of light partners for a fixed heavy vertex

Fix one heavy vertex y of deficiency one. Each light w that y does
not miss can share a neighbor with only one partner z other than w.
Indeed the common row at y,z must see a high vertex missed by w.
That high vertex is unique and determines the row by codegree.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
variable {y z w i : Fin n} {T P : Finset (Fin n)}

def lowMiss (y : Fin n) := (lowSet G q).filter fun w => U G y w = 1

/-- Pointwise form of (11). The low misses cost one less than σ+r. -/
theorem lowMiss_strict (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hy : y ∈ heavyOnes G q)
    (many : 2 ≤ (Xy G q y).card)
    (present : (Xy G q (commonMiss G q y)).Nonempty) :
    ((lowMiss G q y).card:ℤ)+1 ≤ sigma G q y + r G q (commonMiss G q y) := by
  obtain ⟨one,heavy⟩ := mem_filter.mp hy
  have dy : G.degree y = q := by
    have h := (mem_filter.mp one).2
    unfold delta at h
    omega
  obtain ⟨heavy',inv⟩ := common_involution G q free cap heavy many present
  have high := card_le_card (Xy_subset G q free cap heavy')
  rw [inv] at high
  have sub : insert y (lowMiss G q y) ⊆ selected G q y := by
    refine insert_subset (mem_insert_self _ _) ?_
    intro z hz
    obtain ⟨low,miss⟩ := mem_filter.mp hz
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_lowSet G q).mp low,by omega⟩)
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [lowMiss])] at le
  have eq := selected_size G q free hn cap dy
  unfold r
  omega

theorem lowMiss_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hy : y ∈ heavyOnes G q)
    (many : 2 ≤ (Xy G q y).card)
    (present : (Xy G q (commonMiss G q y)).Nonempty) :
    ((lowMiss G q y).card:ℤ) ≤ sigma G q y + r G q (commonMiss G q y) := by
  have := lowMiss_strict G q free hn cap hy many present
  omega

/-- A prescribed partner determines the two low neighbors of its row. -/
theorem partner_twin (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hy : y ∈ ones G q)
    (hz : z ∈ ones G q) (ne : z ≠ y) (hi : i ∈ Xy G q y) (hiz : G.Adj i z) :
    Twin G q i y z := by
  obtain ⟨a,_,twin⟩ := twin_of_one G q free hn cap hy hi
  have h : z = a := by
    by_contra hza
    have full := twin.rest z hiz ne hza
    have low := (mem_lowSet G q).mp (mem_filter.mp hz).1
    omega
  exact h.symm ▸ twin

/-- This form of the commutator argument allows arbitrary low deficiency at w. -/
theorem light_conflict (free : Sparse G 2) (twin : Twin G q i y z)
    (low : w ∈ lowSet G q) (wy : w ≠ y) (wz : w ≠ z)
    (yw : U G y w = 0) (zw : U G z w = 0) :
    ∃ v ∈ highMiss G q w, G.Adj i v := by
  have hiw : ¬ G.Adj i w := by
    intro adj
    have := twin.rest w adj wy wz
    have := (mem_lowSet G q).mp low
    omega
  have di : delta G q i = 0 := by simp [delta,twin.full]
  have dw := low_delta G q low
  have comm := commutator G q free i w
  rw [Matrix.sub_apply,SimpleGraph.adjMatrix_mul_apply,SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply,ite_eq_right hiw,sub_zero,di,sub_zero,one_mul] at comm
  have nn : 0 ≤ ∑ a ∈ G.neighborFinset w, U G i a := sum_nonneg fun a _ => U_nonneg G i a
  obtain ⟨v,hv,miss⟩ := exists_ne_zero_of_sum_ne_zero (by
    omega : (∑ a ∈ G.neighborFinset i, U G a w) ≠ 0)
  have adj := (G.mem_neighborFinset i v).mp hv
  have vy : v ≠ y := by rintro rfl; contradiction
  have vz : v ≠ z := by rintro rfl; contradiction
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,twin.rest v adj vy vz,
    by rw [U_symm]; exact miss⟩,adj⟩

theorem light_column_two (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hy : y ∈ heavyOnes G q)
    (hw : w ∈ lowSet G q) (light : (highMiss G q w).card ≤ 1)
    (sub : P ⊆ ones G q) (ne : ∀ z ∈ P, z ≠ y)
    (share : ∀ z ∈ P, ∃ i ∈ Xy G q y, G.Adj i z)
    (zero : U G y w = 0) :
    (P.filter fun z => U G z w = 0).card ≤ 2 := by
  obtain ⟨one,heavy⟩ := mem_filter.mp hy
  have wy : w ≠ y := by rintro rfl; omega
  let A := P.filter fun z => U G z w = 0
  have roww (z) (hz : z ∈ A.erase w) :
      ∃ i v, Twin G q i y z ∧ v ∈ highMiss G q w ∧ G.Adj i v := by
    obtain ⟨zw,hz⟩ := mem_erase.mp hz
    obtain ⟨hz,miss⟩ := mem_filter.mp hz
    obtain ⟨i,hi,hiz⟩ := share z hz
    have twin := partner_twin G q free hn cap one (sub hz) (ne z hz) hi hiz
    obtain ⟨v,hv,adj⟩ := light_conflict G q free twin hw wy zw.symm zero miss
    exact ⟨i,v,twin,hv,adj⟩
  have single : (A.erase w).card ≤ 1 := by
    refine card_le_one.mpr fun z hz z' hz' => ?_
    obtain ⟨i,v,t,hv,iv⟩ := roww z hz
    obtain ⟨j,v',s,hv',jv⟩ := roww z' hz'
    have eq := card_le_one.mp light v hv v' hv'
    subst v'
    have yv : y ≠ v := by
      have := t.deg_left
      have := (mem_filter.mp hv).2.1
      rintro rfl
      omega
    have pair : (G.commonNeighbors y v).toFinset.card ≤ 1 := by
      rw [Set.toFinset_card]
      exact codegree_bound G (by decide) free yv
    have ij := card_le_one.mp pair i
      (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨t.left.symm,iv.symm⟩)) j
      (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨s.left.symm,jv.symm⟩))
    subst j
    exact t.partner_eq s
  change A.card ≤ 2
  by_cases h : w ∈ A
  · have := card_erase_add_one h
    omega
  rw [erase_eq_of_notMem h] at single
  omega

theorem light_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hy : y ∈ heavyOnes G q)
    (low : T ⊆ lowSet G q) (light : ∀ w ∈ T, (highMiss G q w).card ≤ 1)
    (sub : P ⊆ ones G q) (ne : ∀ z ∈ P, z ≠ y)
    (share : ∀ z ∈ P, ∃ i ∈ Xy G q y, G.Adj i z) :
    (∑ z ∈ P, (T.filter fun w => U G z w = 0).card) ≤
      P.card*(lowMiss G q y).card + 2*T.card := by
  have each (w) (hw : w ∈ T) :
      (P.filter fun z => U G z w = 0).card ≤
        (if w ∈ lowMiss G q y then P.card else 0) + 2 := by
    by_cases hit : w ∈ lowMiss G q y
    · rw [ite_eq_left hit]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    have zero : U G y w = 0 := by
      have h : U G y w ≠ 1 := fun e => hit (mem_filter.mpr ⟨low hw,e⟩)
      simp only [U,Matrix.of_apply,Witness.miss] at h ⊢
      omega
    rw [ite_eq_right hit,zero_add]
    exact light_column_two G q free hn cap hy (low hw) (light w hw) sub ne share zero
  have col := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,mul_comm _ P.card,mul_comm _ 2] at col
  have flip : (∑ z ∈ P, (T.filter fun w => U G z w = 0).card) =
      ∑ w ∈ T, (P.filter fun z => U G z w = 0).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [flip]
  exact col.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)) _)

theorem light_cost_q (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hy : y ∈ heavyOnes G q)
    (low : T ⊆ lowSet G q) (light : ∀ w ∈ T, (highMiss G q w).card ≤ 1)
    (sub : P ⊆ ones G q) (ne : ∀ z ∈ P, z ≠ y)
    (share : ∀ z ∈ P, ∃ i ∈ Xy G q y, G.Adj i z) (size : P.card ≤ q) :
    (∑ z ∈ P, (T.filter fun w => U G z w = 0).card) ≤
      q*(2+(lowMiss G q y).card) + 2*q := by
  have count := (card_le_card low).trans (coverage_costs G q free hn cap hw).2.1
  refine (light_cost G q free hn cap hy low light sub ne share).trans ?_
  linarith only [count,Nat.mul_le_mul_right (lowMiss G q y).card size]

#print axioms lowMiss_strict
#print axioms lowMiss_cost
#print axioms partner_twin
#print axioms light_conflict
#print axioms light_column_two
#print axioms light_cost
#print axioms light_cost_q

end
end Erdos614.Odd.Small
