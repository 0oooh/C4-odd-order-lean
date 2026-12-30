module

public import OddFirstDefs

/-!
# The low vertices outside the single-witness core

Charge each high neighbor of x that is not a single witness to a
second low vertex. Distinct neighbors cannot use the same vertex.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Each vertex sees at most one member of S directly. Every other
neighbor is an outside low, a single witness, or shared with a low
vertex outside the specified set of misses. -/
theorem outside_count (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} (low : S ⊆ lowSet G q)
    (disj : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z))
    (x : Fin n) :
    G.degree x + (S.filter fun y => U G x y = 1).card ≤
      1 + (lowSet G q \ S).card + (singles G q x).card + (lowSet G q).card := by
  let D := S.filter fun y => U G x y = 1
  let R := ((lowSet G q) \ D).erase x
  let F := lowSet G q \ S
  let N := S.filter (G.Adj x)
  let C := fun y => (G.commonNeighbors x y).toFinset
  have one : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    obtain ⟨hzS,hxz⟩ := mem_filter.mp hz
    by_contra ne
    exact Set.disjoint_left.mp (disj y hyS z hzS ne)
      (show x ∈ G.neighborSet y from hxy.symm) hxz.symm
  have cost : (R.biUnion C).card ≤ R.card := by
    have h := card_biUnion_le_card_mul R C 1 (fun y hy => by
      unfold C
      rw [Set.toFinset_card]
      exact codegree_bound G (by decide) free (mem_erase.mp hy).1.symm)
    simpa using h
  have sub : G.neighborFinset x ⊆ (N ∪ F ∪ singles G q x) ∪ R.biUnion C := by
    intro i hi
    have hxi := (G.mem_neighborFinset x i).mp hi
    by_cases hlow : i ∈ lowSet G q
    · apply mem_union_left
      apply mem_union_left
      by_cases hS : i ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hS,hxi⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hlow,hS⟩)
    by_cases shared : i ∈ R.biUnion C
    · exact mem_union_right _ shared
    apply mem_union_left
    apply mem_union_right
    refine (mem_singles G q).mpr
      ⟨outside_low G q cap (mem_compl.mpr hlow),hxi.symm,?_⟩
    intro y hy
    obtain ⟨ne,hiy⟩ := mem_erase.mp hy
    have hyi := ((G.mem_neighborFinset i y).mp hiy).symm
    apply outside_low G q cap
    apply mem_compl.mpr
    intro hyL
    have hm : y ∉ D := by
      intro h
      have hu := (U_zero_iff ne.symm).mpr ⟨i,hxi,hyi⟩
      exact zero_ne_one (hu.symm.trans (mem_filter.mp h).2)
    exact shared (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hyL,hm⟩⟩,
      Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hxi,hyi⟩)⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at count
  have dsub : D ⊆ lowSet G q := (filter_subset _ _).trans low
  have left : R.card ≤ (lowSet G q \ D).card := card_le_card (erase_subset _ _)
  have sum := card_sdiff_add_card_eq_card dsub
  have := card_union_le (N ∪ F) (singles G q x)
  have := card_union_le N F
  change G.degree x + D.card ≤ 1 + F.card + (singles G q x).card + (lowSet G q).card
  omega

theorem outside_miss (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1) (m : ℕ)
    (hd : ∀ x, delta G q x ≤ (m:ℤ))
    (disj : ∀ y ∈ core G q m, ∀ z ∈ core G q m, y ≠ z →
      Disjoint (G.neighborSet y) (G.neighborSet z))
    (size : (core G q m).card ≤ q) {x : Fin n} (hx : x ∈ lowSet G q \ core G q m) :
    ((core G q m).filter fun y => U G x y = 1).card ≤
      2*m+2*(lowSet G q \ core G q m).card+2 := by
  have sub : core G q m ⊆ lowSet G q := filter_subset _ _
  have count := outside_count G q free cap sub disj x
  have sum := card_sdiff_add_card_eq_card sub
  obtain ⟨hxL,hxS⟩ := mem_sdiff.mp hx
  have few : ¬ m ≤ (singles G q x).card := fun h => hxS ((mem_core G q).mpr ⟨hxL,h⟩)
  have dx := hd x
  unfold delta at dx
  omega

#print axioms outside_count
#print axioms outside_miss

end Erdos614.Odd.Small
