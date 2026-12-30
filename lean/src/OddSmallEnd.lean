module

public import OddSmallBlocks

/-!
# The parity contradiction after (14)

Two tested light vertices have at least two common mates. Their images
under the heavy involution witness equality of the two high misses.
The resulting single vertex sees every good heavy vertex, so a tested
light vertex not adjacent to it has no exposed edges.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- For every mate y of x, its image is adjacent to the high miss of x. -/
theorem mate_adj_image (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {x y j : Fin n}
    (hy : y ∈ mates G q x) (hj : j ∈ highMiss G q x) :
    G.Adj j (commonMiss G q y) := by
  obtain ⟨i,hi,twin⟩ := mate_twin G q free hn cap hy
  have heavy := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  exact twin.swap.miss_adj free hn (common_spec G q free cap heavy hi) hj

/-- The mates of two light vertices overlap on more than one point. -/
theorem light_same_miss (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (size : (goodHeavy G q).card ≤ q+10^33) {x z j k : Fin n}
    (hx : x ∈ lightBlock G q) (hz : z ∈ lightBlock G q)
    (hj : j ∈ highMiss G q x) (hk : k ∈ highMiss G q z) :
    j = k := by
  have big : 10^35 ≤ q := le_trans (by decide) hq
  have two : 1 < (mates G q x ∩ mates G q z).card := by
    have union : mates G q x ∪ mates G q z ⊆ goodHeavy G q :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card union
    have := card_union_add_card_inter (mates G q x) (mates G q z)
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hz).2
    omega
  by_contra ne
  have inj : (mates G q x ∩ mates G q z).card ≤ (G.commonNeighbors j k).toFinset.card := by
    refine card_le_card_of_injOn (commonMiss G q) ?_ ?_
    · intro y hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      exact Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr
        ⟨mate_adj_image G q free hn cap a hj,mate_adj_image G q free hn cap b hk⟩)
    · have inv (y) (hy : y ∈ mates G q x ∩ mates G q z) :
          commonMiss G q (commonMiss G q y) = y :=
        (block_involution G q free cap (by omega) (mem_filter.mp (mem_inter.mp hy).1).1).2
      intro a ha b hb eq
      exact (inv a ha).symm.trans ((congrArg (commonMiss G q) eq).trans (inv b hb))
  rw [Set.toFinset_card] at inj
  exact two.not_ge (inj.trans (codegree_bound G (by decide) free ne))

theorem second_end (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (odd : q%2=1) (hq : 10^100 ≤ q)
    (size : (goodHeavy G q).card ≤ q+10^33)
    (part : ∀ y ∈ goodHeavy G q, 6*q ≤ 10*(partners G q y ∩ lightBlock G q).card)
    {A : Finset (Fin n)} (sub : A ⊆ lightBlock G q) (plenty : 2 ≤ A.card)
    (few : 2*(lightBlock G q \ A).card ≤ q)
    (dj : ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z))
    (high : ∀ x ∈ A, (highMiss G q x).Nonempty)
    (low : ∀ x ∈ A, G.neighborFinset x ∩ lowSet G q ⊆ goodHeavy G q) : False := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp plenty
  obtain ⟨j,hj⟩ := high a ha
  have common (x) (hx : x ∈ A) : j ∈ highMiss G q x := by
    obtain ⟨k,hk⟩ := high x hx
    rwa [light_same_miss G q free hn cap hq size (sub ha) (sub hx) hj hk]
  have all (y) (hy : y ∈ goodHeavy G q) : G.Adj j y := by
    obtain ⟨hy',inv⟩ := block_involution G q free cap (le_trans (by decide) hq) hy
    have partner : ∃ x ∈ A, x ∈ partners G q (commonMiss G q y) := by
      by_contra! bad
      have incl : partners G q (commonMiss G q y) ∩ lightBlock G q ⊆ lightBlock G q \ A := by
        intro x hx
        obtain ⟨hp,ht⟩ := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨ht,fun h => bad x h hp⟩
      have := card_le_card incl
      have := part _ hy'
      omega
    obtain ⟨x,hx,hp⟩ := partner
    have hm : commonMiss G q y ∈ mates G q x := mem_filter.mpr ⟨hy',hp⟩
    have h := mate_adj_image G q free hn cap hm (common x hx)
    rwa [inv] at h
  have spare : ∃ x ∈ A, ¬ G.Adj x j := by
    by_contra! bad
    exact Set.disjoint_left.mp (dj a (sub ha) b (sub hb) ne)
      (show j ∈ G.neighborSet a from bad a ha) (bad b hb)
  obtain ⟨x,hx,nadj⟩ := spare
  have dx : G.degree x = q := by
    have h := (mem_filter.mp (light_one G q (sub hx))).2
    unfold delta at h
    omega
  have empty : exposed G x = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have adj := (G.mem_neighborFinset x y).mp hy
    by_cases h : y ∈ lowSet G q
    · have jx := (mem_filter.mp (common x hx)).2
      have xj : x ≠ j := by rintro rfl; omega
      exact False.elim (jx.2 ((U_zero_iff xj).mpr
        ⟨y,adj,all y (low x hx (mem_inter.mpr ⟨hy,h⟩))⟩))
    by_contra miss
    have ymiss : y ∈ highMiss G q x :=
      mem_filter.mpr ⟨mem_univ _,outside_low G q cap (mem_compl.mpr h),miss⟩
    have eq := card_le_one.mp (light_miss G q (sub hx)) y ymiss j (common x hx)
    exact nadj (eq ▸ adj)
  have parity := exposed_parity G free x
  omega

#print axioms mate_adj_image
#print axioms light_same_miss
#print axioms second_end
end Erdos614.Odd.Small
