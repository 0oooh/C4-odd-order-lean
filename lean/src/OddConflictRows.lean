module

public import OddSingleMiss

/-!
# Many representatives at one end of a conflict

For a good row at x the weight of its other neighbors counts deficiencies.
These other neighborhoods are disjoint as the row varies. Their total
weight is at most q+1, so a scarcity of single witnesses forces many
rows of weight exactly one.
-/

@[expose] public section
namespace Erdos614.Odd.Cover.Conflict
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) {S : Finset (Fin n)} {x i : Fin n}

def rows (S : Finset (Fin n)) (x : Fin n) := (good G q S).filter (G.Adj x)

def rest (x i : Fin n) := (G.neighborFinset i).erase x

def weight (x i : Fin n) := ∑ v ∈ rest G x i, delta G q v

theorem large_rows {h : ℕ} (hx : x ∈ survivors G q S h) :
    q+1 ≤ (rows G q S x).card + h := by
  have he := (mem_filter.mp hx).2
  unfold B hits at he
  unfold rows
  omega

theorem full (hi : i ∈ rows G q S x) : G.degree i = q+1 :=
  (mem_filter.mp (mem_filter.mp hi).1).2.1

theorem link (hi : i ∈ rows G q S x) : G.Adj i x := (mem_filter.mp hi).2.symm

theorem card_rest (hi : i ∈ rows G q S x) : (rest G x i).card = q := by
  rw [rest, card_erase_of_mem ((G.mem_neighborFinset i x).mpr (link G q hi)),
    SimpleGraph.card_neighborFinset_eq_degree, full G q hi]
  omega

theorem outside (hx : x ∈ S) (hi : i ∈ rows G q S x) {v : Fin n}
    (hv : v ∈ rest G x i) : v ∉ S := by
  intro hvS
  have h : (S.filter (G.Adj i)).card ≤ 1 := (mem_filter.mp (mem_filter.mp hi).1).2.2.le
  exact (mem_erase.mp hv).1 (card_le_one.mp h v
    (mem_filter.mpr ⟨hvS, (G.mem_neighborFinset i v).mp (mem_erase.mp hv).2⟩)
    x (mem_filter.mpr ⟨hx, link G q hi⟩))

theorem apart (free : Sparse G 2) {I : Finset (Fin n)} (sub : I ⊆ rows G q S x) :
    (I : Set (Fin n)).PairwiseDisjoint (rest G x) := by
  intro a ha b hb ne
  refine disjoint_left.mpr fun v hva hvb => ?_
  have h : (G.commonNeighbors a b).toFinset.card ≤ 1 := by
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) free ne
  obtain ⟨hvx,hav⟩ := mem_erase.mp hva
  exact hvx (card_le_one.mp h v (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr
    ⟨(G.mem_neighborFinset a v).mp hav,(G.mem_neighborFinset b v).mp (mem_erase.mp hvb).2⟩))
    x (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨link G q (sub ha),link G q (sub hb)⟩)))

theorem mass (free : Sparse G 2) (hn : n = q^2+q) (hi : i ∈ rows G q S x) :
    u G i = delta G q x - 1 + weight G q x i := by
  have hz : delta G q i = 0 := by simp [delta, full G q hi]
  rw [row G q free (by simpa [pow_two] using hn),hz,mul_zero,
    ← add_sum_erase _ _ ((G.mem_neighborFinset i x).mpr (link G q hi)),weight,rest]
  ring

theorem weight_le (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    (hx : x ∈ S) {I : Finset (Fin n)} (sub : I ⊆ rows G q S x) :
    (∑ i ∈ I, weight G q x i) ≤ (q:ℤ)+1 := by
  have disj : Disjoint S (I.biUnion (rest G x)) := by
    refine disjoint_left.mpr fun v hv h => ?_
    obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp h
    exact outside G q hx (sub hi) hiv hv
  have budget : (∑ j ∈ S ∪ I.biUnion (rest G x), delta G q j) ≤ W G q := by
    rw [← sum_delta]
    exact sum_le_univ_sum_of_nonneg fun j => delta_nonneg cap j
  rw [sum_union disj,sum_biUnion (apart G q free sub)] at budget
  have paid : (S.card : ℤ) ≤ ∑ i ∈ S, delta G q i := by
    simpa using sum_le_sum (s := S) fun i hi => low_delta G q (low hi)
  unfold weight
  omega

theorem weight_pos (cap : ∀ i, G.degree i ≤ q+1)
    (hi : i ∈ rows G q S x) (ns : i ∉ singles G q x) :
    1 ≤ weight G q x i := by
  by_contra! h
  apply ns
  refine (mem_singles G q).mpr ⟨full G q hi,link G q hi,?_⟩
  intro v hv
  have hle : delta G q v ≤ weight G q x i := single_le_sum
    (f := delta G q) (fun j _ => delta_nonneg cap j) hv
  have := cap v
  unfold delta at hle
  omega

theorem one_exists (cap : ∀ i, G.degree i ≤ q+1)
    (one : weight G q x i = 1) :
    ∃ v ∈ rest G x i, v ∈ lowSet G q := by
  obtain ⟨v,hv,h⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ v ∈ rest G x i, delta G q v) ≠ 0 by rw [← weight, one]; decide)
  refine ⟨v,hv,(mem_lowSet G q).mpr ?_⟩
  have := cap v
  unfold delta at h
  omega

theorem row_count (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    {h : ℕ} (hx : x ∈ survivors G q S h) (few : (singles G q x).card < h) :
    ∃ J ⊆ rows G q S x, q + 3 ≤ J.card + 4*h ∧ ∀ j ∈ J, weight G q x j = 1 := by
  let I := rows G q S x \ singles G q x
  let J := I.filter fun j => weight G q x j = 1
  have sub : I ⊆ rows G q S x := sdiff_subset
  have card : q+2 ≤ I.card + 2*h := by
    have he := card_le_card (show rows G q S x ⊆ I ∪ singles G q x from by
      intro i hi
      by_cases e : i ∈ singles G q x
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩))
    have := card_union_le I (singles G q x)
    have := large_rows G q hx
    omega
  have total := weight_le G q free cap hw low large (mem_filter.mp hx).1 sub
  have each (i : Fin n) (hi : i ∈ I) :
      2 ≤ weight G q x i + (if weight G q x i = 1 then (1:ℤ) else 0) := by
    have := weight_pos G q cap (sub hi) (mem_sdiff.mp hi).2
    split <;> omega
  have both := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at both
  refine ⟨J,(filter_subset _ _).trans sub,?_,fun j hj => (mem_filter.mp hj).2⟩
  unfold J
  omega

theorem targets (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hx : x ∈ S) {J : Finset (Fin n)} (sub : J ⊆ rows G q S x)
    (one : ∀ j ∈ J, weight G q x j = 1) :
    ∃ T ⊆ lowSet G q \ S, J.card ≤ T.card ∧
      ∀ w ∈ T, ∃ j ∈ J, G.Adj j w := by
  let F := fun j => rest G x j ∩ lowSet G q
  have hd : (J : Set (Fin n)).PairwiseDisjoint F := by
    intro a ha b hb ne
    exact (apart G q free sub ha hb ne).mono inter_subset_left inter_subset_left
  refine ⟨J.biUnion F, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp hw
    obtain ⟨hr,hl⟩ := mem_inter.mp hjw
    exact mem_sdiff.mpr ⟨hl,outside G q hx (sub hj) hr⟩
  · rw [card_biUnion hd]
    have each (j : Fin n) (hj : j ∈ J) : 1 ≤ (F j).card := by
      obtain ⟨w,hw,h⟩ := one_exists G q cap (one j hj)
      exact card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,h⟩⟩
    simpa using sum_le_sum each
  · intro w hw
    obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp hw
    exact ⟨j,hj,(G.mem_neighborFinset j w).mp (mem_erase.mp (mem_inter.mp hjw).1).2⟩

/-- A low vertex outside S spoils at most one candidate row at x. -/
theorem avoid_cut (free : Sparse G 2) (hx : x ∈ S) (Z : Finset (Fin n))
    (out : ∀ v ∈ Z, v ∉ S) :
    ((rows G q S x).filter (fun i => ∃ v ∈ Z, G.Adj i v)).card ≤ Z.card := by
  let F := fun v => (G.commonNeighbors x v).toFinset
  have sub : (rows G q S x).filter (fun i => ∃ v ∈ Z, G.Adj i v) ⊆ Z.biUnion F := by
    intro i hi
    obtain ⟨hi,v,hv,hiv⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨v,hv,Set.mem_toFinset.mpr
      (G.mem_commonNeighbors.mpr ⟨(link G q hi).symm,hiv.symm⟩)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have each (v) (hv : v ∈ Z) : (F v).card ≤ 1 := by
    unfold F
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) free (by rintro rfl; exact out _ hv hx)
  simpa using sum_le_sum each

/-- At most one row at x has more than half the total weight budget. -/
theorem heavy_cut (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    (hx : x ∈ S) :
    ((rows G q S x).filter (fun i => (q:ℤ)+1 < 2*weight G q x i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have sub : ({i,j} : Finset (Fin n)) ⊆ rows G q S x :=
    insert_subset (mem_filter.mp hi).1 (singleton_subset_iff.mpr (mem_filter.mp hj).1)
  have h := weight_le G q free cap hw low large hx sub
  rw [sum_pair ne] at h
  have bi := (mem_filter.mp hi).2
  have bj := (mem_filter.mp hj).2
  omega

theorem retained (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    {h : ℕ} (hx : x ∈ survivors G q S h) (T : Finset (Fin n))
    (out : T ⊆ lowSet G q \ S) (many : q+3 ≤ T.card + 4*h) :
    ∃ I ⊆ rows G q S x, q+2 ≤ I.card + 5*h ∧
      (∀ i ∈ I, 2*weight G q x i ≤ (q:ℤ)+1) ∧
      ∀ i ∈ I, ∀ v ∈ rest G x i, v ∈ lowSet G q → v ∈ T := by
  let Z := (lowSet G q \ S) \ T
  let A := (rows G q S x).filter (fun i => ∃ v ∈ Z, G.Adj i v)
  let B' := (rows G q S x).filter (fun i => (q:ℤ)+1 < 2*weight G q x i)
  let I := rows G q S x \ (A ∪ B')
  have sub : I ⊆ rows G q S x := sdiff_subset
  have hS := (mem_filter.mp hx).1
  refine ⟨I,sub,?_,?_,?_⟩
  · have l : ((lowSet G q).card:ℤ) ≤ W G q := by
      have s := sum_le_sum (s := lowSet G q) (fun j hj => low_delta G q hj)
      rw [sum_low_delta G q cap] at s
      simpa using s
    have z : Z.card + 2 ≤ 4*h := by
      unfold Z
      rw [card_sdiff_of_subset out,card_sdiff_of_subset low]
      have t := card_le_card out
      rw [card_sdiff_of_subset low] at t
      omega
    have ca : A.card ≤ Z.card :=
      avoid_cut G q free hS Z (fun _ hv => (mem_sdiff.mp (mem_sdiff.mp hv).1).2)
    have cb : B'.card ≤ 1 := heavy_cut G q free cap hw low large hS
    have cu := card_union_le A B'
    have cr := large_rows G q hx
    have split : (rows G q S x).card ≤ I.card + (A ∪ B').card := by
      refine (card_le_card (show rows G q S x ⊆ I ∪ (A ∪ B') from ?_)).trans (card_union_le _ _)
      intro i hi
      by_cases e : i ∈ A ∪ B'
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
    omega
  · intro i hi
    by_contra! e
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (show i ∈ B' from mem_filter.mpr ⟨sub hi,e⟩))
  · intro i hi v hv hl
    by_contra ht
    have hz : v ∈ Z := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hl,outside G q hS (sub hi) hv⟩,ht⟩
    have ha : i ∈ A := mem_filter.mpr
      ⟨sub hi,v,hz,(G.mem_neighborFinset i v).mp (mem_erase.mp hv).2⟩
    exact (mem_sdiff.mp hi).2 (mem_union_left _ ha)

/-- Omitting all low vertices from the union loses at most q+1 vertices. -/
theorem retained_union (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    {h : ℕ} (hx : x ∈ S) {I : Finset (Fin n)} (sub : I ⊆ rows G q S x)
    (many : q+2 ≤ I.card + 5*h) :
    (lowSet G q)ᶜ.card ≤ ((I.biUnion (rest G x)) \ lowSet G q).card + 5*q*h := by
  let R := I.biUnion (rest G x)
  have cr : R.card = I.card * q := by
    rw [show R = I.biUnion (rest G x) by rfl,card_biUnion (apart G q free sub)]
    exact sum_const_nat fun i hi => card_rest G q (sub hi)
  have cL : ((lowSet G q).card:ℤ) ≤ W G q := by
    have s := sum_le_sum (s := lowSet G q) (fun j hj => low_delta G q hj)
    rw [sum_low_delta G q cap] at s
    simpa using s
  have int : (R ∩ lowSet G q).card ≤ q+1 := by
    have inc : R ∩ lowSet G q ⊆ lowSet G q \ S := by
      intro v hv
      obtain ⟨hr,hl⟩ := mem_inter.mp hv
      obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp hr
      exact mem_sdiff.mpr ⟨hl,outside G q hx (sub hi) hiv⟩
    refine (card_le_card inc).trans ?_
    rw [card_sdiff_of_subset low]
    omega
  have pos : 0 < (lowSet G q).card := card_pos.mpr ⟨x,low hx⟩
  have split : (lowSet G q).card + (lowSet G q)ᶜ.card = n := by simp
  have rem := card_sdiff_add_card_inter R (lowSet G q)
  change (lowSet G q)ᶜ.card ≤ (R \ lowSet G q).card + 5*q*h
  linarith only [cr,int,pos,split,rem,hn,Nat.mul_le_mul_right q many]

#print axioms row_count
#print axioms targets
#print axioms retained
#print axioms retained_union

end
end Erdos614.Odd.Cover.Conflict
