module

public import OddSmallDisjoint
public import OddSmallBlocks

/-!
# Equality in the light vertex estimate (14)

Every missed heavy vertex supplies a distinct heavy neighbor via the
common-miss involution. The row identity then forces equality between
the heavy neighbor count and the whole low-neighbor weight.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Two missed endpoints at a representing row force adjacency to its unique miss. -/
theorem two_misses_adj (free : Sparse G 2) (hn : n = q^2+q)
    {i x y z v : Fin n} (twin : Twin G q i y z) (dx : G.degree x = q)
    (ix : ¬ G.Adj i x) (my : U G x y = 1) (mz : U G x z = 1) (hv : U G i v = 1) :
    G.Adj x v := by
  have hy := (G.mem_neighborFinset i y).mpr twin.left
  have hz := (G.mem_neighborFinset i z).mpr twin.right
  have two : 2 ≤ ∑ a ∈ G.neighborFinset i, U G a x := by
    rw [← add_sum_erase _ _ hy]
    have h := single_le_sum (f := fun a => U G a x) (fun a _ => U_nonneg G a x)
      (mem_erase.mpr ⟨twin.ne.symm,hz⟩)
    rw [U_symm G z x,mz] at h
    rw [U_symm G y x,my]
    omega
  have diff : delta G q x - delta G q i = 1 := by simp [delta,dx,twin.full]
  have comm := commutator G q free i x
  rw [Matrix.sub_apply,SimpleGraph.adjMatrix_mul_apply,SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply,ite_eq_right ix,sub_zero,diff,one_mul] at comm
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero (by
    omega : (∑ a ∈ G.neighborFinset x, U G i a) ≠ 0)
  have h' : U G i a = 1 := by
    simp only [U,Matrix.of_apply,Witness.miss] at h ⊢
    omega
  rw [← (twin.unique_miss free hn).unique h' hv]
  exact (G.mem_neighborFinset x a).mp ha

/-- For x in the light block, each heavy miss supplies a neighbor in the heavy block. -/
theorem light_adj_image (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (part : ∀ y ∈ goodHeavy G q, 6*q ≤ 10*(partners G q y ∩ lightBlock G q).card)
    (dj : ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z))
    {x y : Fin n} (hx : x ∈ lightBlock G q) (hy : y ∈ goodHeavy G q)
    (miss : U G x y = 1) : G.Adj x (commonMiss G q y) := by
  have two : 1 < (partners G q y ∩ lightBlock G q).card := by
    have := part y hy
    omega
  have other : ∃ z ∈ partners G q y ∩ lightBlock G q, x ≠ z := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
    by_cases e : x = a
    · exact ⟨b,hb,e.symm ▸ ne⟩
    exact ⟨a,ha,e⟩
  obtain ⟨z,hz,ne⟩ := other
  obtain ⟨hp,ht⟩ := mem_inter.mp hz
  obtain ⟨i,hi,twin⟩ := mate_twin G q free hn cap
    (show y ∈ mates G q z from mem_filter.mpr ⟨hy,hp⟩)
  have ix : ¬ G.Adj i x := fun h => Set.disjoint_left.mp (dj x hx z ht ne)
    (show i ∈ G.neighborSet x from h.symm) twin.right.symm
  have heavy := (mem_filter.mp (mem_filter.mp hy).1).2
  exact two_misses_adj G q free hn twin (one_degree G q (light_one G q hx))
    ix miss (light_miss_each G q dj hx ht ne) (common_spec G q free cap heavy hi)

/-- The two tight inequalities in (14) force a high miss and exclude every
low neighbor outside the heavy block. -/
theorem row_equality (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (part : ∀ y ∈ goodHeavy G q, 6*q ≤ 10*(partners G q y ∩ lightBlock G q).card)
    (dj : ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z))
    {D : Finset (Fin n)} (incl : lightBlock G q ⊆ D) (less : D.card < q)
    {x : Fin n} (hx : x ∈ lightBlock G q)
    (avoid : ∀ w ∈ leftover G q \ D, U G x w ≠ 1) :
    (highMiss G q x).Nonempty ∧ G.neighborFinset x ∩ lowSet G q ⊆ goodHeavy G q := by
  let M := (goodHeavy G q).filter fun y => U G x y = 1
  let B := (goodHeavy G q).filter (G.Adj x)
  let L := (lowSet G q).filter (G.Adj x)
  have cov : selected G q x ⊆ D ∪ M := by
    intro y hy
    by_cases hD : y ∈ D
    · exact mem_union_left _ hD
    rcases mem_insert.mp hy with rfl|h
    · exact (hD (incl hx)).elim
    obtain ⟨_,dy,nz⟩ := mem_filter.mp h
    have miss : U G x y = 1 := by
      simp only [U,Matrix.of_apply,Witness.miss] at nz ⊢
      omega
    refine mem_union_right _ (mem_filter.mpr ⟨?_,miss⟩)
    by_contra hb
    have out : y ∈ leftover G q \ D := mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨(mem_lowSet G q).mpr dy,fun h => (mem_union.mp h).elim hb (fun a => hD (incl a))⟩,hD⟩
    exact avoid y out miss
  have inv (y) (hy : y ∈ M) := block_involution G q free cap
    (le_trans (by decide) hq) (mem_filter.mp hy).1
  have count : M.card ≤ B.card := by
    refine card_le_card_of_injOn (commonMiss G q) ?_ ?_
    · intro y hy
      obtain ⟨hb,miss⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(inv y hy).1,light_adj_image G q free hn cap hq part dj hx hb miss⟩
    intro a ha b hb eq
    exact (inv a ha).2.symm.trans ((congrArg (commonMiss G q) eq).trans (inv b hb).2)
  have sub : B ⊆ L := by
    intro y hy
    obtain ⟨hb,adj⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (heavy_one G q hb)).1,adj⟩
  have up := (card_le_card cov).trans (card_union_le D M)
  have bound := card_le_card sub
  have weight : (L.card:ℤ) ≤ sigma G q x := hits_le_weight G q cap x
  have row := selected_size G q free hn cap (one_degree G q (light_one G q hx))
  have high := light_miss G q hx
  refine ⟨card_pos.mp (by omega),?_⟩
  have eq : B = L := eq_of_subset_of_card_le sub (by omega)
  intro y hy
  obtain ⟨adj,hlo⟩ := mem_inter.mp hy
  have mem : y ∈ L := mem_filter.mpr ⟨hlo,(G.mem_neighborFinset x y).mp adj⟩
  rw [← eq] at mem
  exact (mem_filter.mp mem).1

#print axioms two_misses_adj
#print axioms light_adj_image
#print axioms row_equality
end Erdos614.Odd.Small
