module
public import OddSmallDisjoint
public import OddFirstCore

/-!
# Many single witnesses at the ends of an intersection
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem meet_once {T : Finset (Fin n)}
    (dj : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → Disjoint (G.neighborSet x) (G.neighborSet z))
    (v : Fin n) : (G.neighborFinset v ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨h3,h4⟩ := mem_inter.mp hz
  by_contra ne
  exact Set.disjoint_left.mp (dj x h2 z h4 ne)
    (show v ∈ G.neighborSet x from ((G.mem_neighborFinset v x).mp h1).symm)
    ((G.mem_neighborFinset v z).mp h3).symm

theorem shared_count (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {T : Finset (Fin n)}
    (dj : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → Disjoint (G.neighborSet x) (G.neighborSet z))
    {v w : Fin n} (adj : G.Adj w v) :
    G.degree w ≤ 3 + (lowSet G q \ (G.neighborFinset v ∪ T)).card +
      (singles G q w).card +
      (lowSet G q \ (G.neighborFinset v ∪ (T.filter fun z => U G w z = 1))).card := by
  let A := G.neighborFinset w ∩ G.neighborFinset v
  have ov : A.card ≤ 1 := by
    have eq : A = (G.commonNeighbors w v).toFinset := by
      ext i
      simp [A,SimpleGraph.mem_commonNeighbors]
    rw [eq,Set.toFinset_card]
    exact codegree_bound G (by decide) free adj.ne
  let B := G.neighborFinset w ∩ T
  let N := G.neighborFinset v
  let R := lowSet G q \ (N ∪ (T.filter fun z => U G w z = 1))
  let M := lowSet G q \ (N ∪ T)
  let F := fun z => (G.commonNeighbors w z).toFinset
  have count : (R.biUnion F).card ≤ R.card := by
    have h := card_biUnion_le_card_mul R F 1 (fun z hz => by
      unfold F
      rw [Set.toFinset_card]
      have ne : w ≠ z := by
        rintro rfl
        exact (mem_sdiff.mp hz).2 (mem_union_left _ ((G.mem_neighborFinset v w).mpr adj.symm))
      exact codegree_bound G (by decide) free ne)
    simpa using h
  have sub : G.neighborFinset w ⊆ insert v (A ∪ B ∪ M ∪ singles G q w ∪ R.biUnion F) := by
    intro i hi
    by_cases he : i = v
    · exact mem_insert.mpr (Or.inl he)
    apply mem_insert_of_mem
    have wi := (G.mem_neighborFinset w i).mp hi
    by_cases hl : i ∈ lowSet G q
    · apply mem_union_left
      apply mem_union_left
      by_cases ha : i ∈ N
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hi,ha⟩))
      by_cases hb : i ∈ T
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi,hb⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨hl,by simp [ha,hb]⟩)
    by_cases shared : i ∈ R.biUnion F
    · exact mem_union_right _ shared
    apply mem_union_left
    apply mem_union_right
    refine (mem_singles G q).mpr ⟨outside_low G q cap (mem_compl.mpr hl),wi.symm,?_⟩
    intro z hz
    obtain ⟨zne,hiz⟩ := mem_erase.mp hz
    have zi := ((G.mem_neighborFinset i z).mp hiz).symm
    apply outside_low G q cap
    apply mem_compl.mpr
    intro zlow
    have wi' : i ∈ F z := Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨wi,zi⟩)
    have no : z ∉ N := by
      intro inN
      have hv : v ∈ F z := Set.mem_toFinset.mpr
        (G.mem_commonNeighbors.mpr ⟨adj,((G.mem_neighborFinset v z).mp inN).symm⟩)
      have size : (F z).card ≤ 1 := by
        unfold F
        rw [Set.toFinset_card]
        exact codegree_bound G (by decide) free zne.symm
      exact he (card_le_one.mp size i wi' v hv)
    have zero := (U_zero_iff zne.symm).mpr ⟨i,wi,zi⟩
    have zr : z ∈ R := mem_sdiff.mpr ⟨zlow,by simp [no,zero]⟩
    exact shared (mem_biUnion.mpr ⟨z,zr,wi'⟩)
  have le := (card_le_card sub).trans (card_insert_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at le
  have b : B.card ≤ 1 := meet_once G dj w
  have := card_union_le A B
  have := card_union_le (A ∪ B) M
  have := card_union_le (A ∪ B ∪ M) (singles G q w)
  have := card_union_le (A ∪ B ∪ M ∪ singles G q w) (R.biUnion F)
  change G.degree w ≤ 3 + M.card + (singles G q w).card + R.card
  omega

#print axioms meet_once
#print axioms shared_count
end
end Erdos614.Odd.Small
