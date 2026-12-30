module
public import OddLinear

/-!
# Eliminating degrees above q+1 after a deletion argument

The deletion hypothesis forces each excessive vertex to see every low
vertex. Two excessive vertices would leave insufficient low weight.
For a unique excessive vertex, odd parity forces a strict loss.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem remove_excess (hf : Sparse G 2) (hn : n = q^2+q+1)
    (odd : q%2=1) (hw : W G q ≤ (q:ℤ)-1)
    (del : ∀ x, G.degree x ≤ q → ∀ v, q+1 < G.degree v →
      G.degree v = q+2 ∧ G.Adj v x) : ∀ i, G.degree i ≤ q+1 := by
  intro v
  by_contra! high
  have pos : 0 < q := by omega
  have deficit : delta G q v ≤ -1 := by unfold delta; omega
  have row := plane_row G q hf hn v
  have need : (q:ℤ) ≤ ∑ x ∈ G.neighborFinset v, delta G q x := by
    linarith only [row, u_nonneg G v, mul_le_mul_of_nonneg_left deficit (Int.natCast_nonneg q)]
  have ex : ∃ x ∈ G.neighborFinset v, G.degree x ≤ q := by
    by_contra! no
    have le : (∑ x ∈ G.neighborFinset v, delta G q x) ≤ 0 := by
      refine sum_nonpos fun x hx => ?_
      have := no x hx
      unfold delta
      omega
    omega
  obtain ⟨x,hx,low⟩ := ex
  obtain ⟨dv,vx⟩ := del x low v high
  have other (w) (ne : w ≠ v) : G.degree w ≤ q+1 := by
    by_contra! large
    have wx := (del x low w large).2
    have pair : (G.commonNeighbors w v).toFinset.card ≤ 1 := by
      rw [Set.toFinset_card]
      exact codegree_bound G (by decide) hf ne
    have dx : 2 ≤ G.degree x := by
      have sub : ({w,v} : Finset (Fin n)) ⊆ G.neighborFinset x :=
        insert_subset ((G.mem_neighborFinset x w).mpr wx.symm)
          (singleton_subset_iff.mpr ((G.mem_neighborFinset x v).mpr vx.symm))
      simpa [ne] using card_le_card sub
    have nonpos : (∑ y ∈ (G.neighborFinset v).erase x, delta G q y) ≤ 0 := by
      refine sum_nonpos fun y hy => ?_
      by_contra! hypos
      have dy : G.degree y ≤ q := by unfold delta at hypos; omega
      have wy := (del y dy w large).2
      have vy := (del y dy v high).2
      exact (mem_erase.mp hy).1 (card_le_one.mp pair y
        (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨wy,vy⟩)) x
        (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨wx,vx⟩)))
    rw [← add_sum_erase _ _ hx] at need
    have bound : delta G q x < q := by unfold delta; omega
    omega
  have ub : (∑ x ∈ G.neighborFinset v, delta G q x) ≤
      ∑ x ∈ univ.erase v, delta G q x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_erase.mpr ⟨((G.mem_neighborFinset v i).mp hi).ne.symm,mem_univ _⟩
    · intro i hi _
      have := other i (mem_erase.mp hi).1
      unfold delta
      omega
  have parity := exposed_parity G hf v
  have nn : 0 ≤ exposed G v := sum_nonneg fun i _ => U_nonneg G v i
  have le : exposed G v ≤ u G v := sum_le_univ_sum_of_nonneg fun i => U_nonneg G v i
  have de : delta G q v = -1 := by unfold delta; omega
  rw [← sum_delta G q,← add_sum_erase _ _ (mem_univ v),de] at hw
  rw [de,mul_neg_one] at row
  omega

#print axioms remove_excess

end
end Erdos614.Odd.Plane
