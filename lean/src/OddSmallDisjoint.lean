module
public import OddSmallBlocks

/-!
# Pairwise disjointness of the light block
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem one_degree {x} (hx : x ∈ ones G q) : G.degree x = q := by
  have := (mem_filter.mp hx).2
  unfold delta at this
  omega

theorem light_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (size : (goodHeavy G q).card ≤ q+10^33) :
    ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z) := by
  intro x hx z hz ne
  let T := mates G q x ∩ mates G q z
  have many : 2 ≤ T.card := by
    have hzx := (mem_filter.mp hx).2
    have hzz := (mem_filter.mp hz).2
    have sub : mates G q x ∪ mates G q z ⊆ goodHeavy G q :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card sub
    have := card_union_add_card_inter (mates G q x) (mates G q z)
    unfold T
    omega
  refine light_pair free (one_degree G q (light_one G q hz)) ne (light_miss G q hz) many ?_
  intro y hy
  obtain ⟨hyx,hyz⟩ := mem_inter.mp hy
  obtain ⟨i,_,ti⟩ := mate_twin G q free hn cap hyx
  obtain ⟨j,_,tj⟩ := mate_twin G q free hn cap hyz
  exact ⟨tj.ne,⟨i,ti.swap⟩,j,tj.left.symm,tj.right.symm⟩

theorem light_miss_each (dj : ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z))
    {x z} (hx : x ∈ lightBlock G q) (hz : z ∈ lightBlock G q) (ne : x ≠ z) :
    U G x z = 1 := by
  have notzero : U G x z ≠ 0 := by
    intro zero
    obtain ⟨v,hv,hv'⟩ := (U_zero_iff ne).mp zero
    exact Set.disjoint_left.mp (dj x hx z hz ne) (show v ∈ G.neighborSet x from hv) hv'
  simp only [U, Matrix.of_apply,Witness.miss] at notzero ⊢
  omega

#print axioms one_degree
#print axioms light_disjoint
#print axioms light_miss_each
end
end Erdos614.Odd.Small
