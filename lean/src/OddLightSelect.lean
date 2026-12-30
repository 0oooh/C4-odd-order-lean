module

public import OddLightPair

/-!
# Selecting a light side in a dense auxiliary graph

Count auxiliary edges in both directions. If one side has a typical
heavy endpoint, all its typical heavy partners have representing rows
missing the same vertex. Their total number is bounded by a single
missing row sum. This leaves many light vertices on the other side.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def partners (T : Finset (Fin n)) (y : Fin n) :=
  T.filter fun w => ∃ i, Twin G q i y w

private def partnerRows (T : Finset (Fin n)) (y : Fin n) :=
  univ.filter fun i => ∃ w ∈ T, Twin G q i y w

def typical (S T : Finset (Fin n)) :=
  S.filter fun y => 3*q ≤ 4*(partners G q T y).card

theorem transpose_partners (S T : Finset (Fin n)) :
    (∑ y ∈ S, (partners G q T y).card) = ∑ w ∈ T, (partners G q S w).card := by
  simp only [partners, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  have he : (∃ i, Twin G q i y w) ↔ ∃ i, Twin G q i w y :=
    ⟨fun ⟨i,h⟩ => ⟨i,h.swap⟩, fun ⟨i,h⟩ => ⟨i,h.swap⟩⟩
  simp only [he]

private theorem partners_le_rows (T : Finset (Fin n)) (y : Fin n) :
    (partners G q T y).card ≤ (partnerRows G q T y).card := by
  let f (w) := if h : ∃ i, Twin G q i y w then Classical.choose h else y
  have hf (w) (hw : w ∈ partners G q T y) : Twin G q (f w) y w := by
    have h := (mem_filter.mp hw).2
    rw [show f w = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  refine card_le_card_of_injOn f ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, w, (mem_filter.mp hw).1, hf w hw⟩
  · intro w hw a ha he
    have hh := hf w hw
    rw [he] at hh
    exact hh.partner_eq (hf a ha)

theorem partners_le (T : Finset (Fin n)) (y : Fin n) :
    (partners G q T y).card ≤ q := by
  rcases (partners G q T y).eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  obtain ⟨i,hi⟩ := (mem_filter.mp hw).2
  have sub : partnerRows G q T y ⊆ G.neighborFinset y := by
    intro j hj
    obtain ⟨a,_,hja⟩ := (mem_filter.mp hj).2
    exact (G.mem_neighborFinset y j).mpr hja.left.symm
  exact (partners_le_rows G q T y).trans ((card_le_card sub).trans_eq
    ((G.card_neighborFinset_eq_degree y).trans hi.deg_left))

/-- Under the density hypothesis, fewer than nine percent of q
vertices fail the three-quarters cutoff on either side. -/
theorem typical_many {S T : Finset (Fin n)} (hq : 1000 ≤ q)
    (size : 1000*S.card ≤ 1002*q)
    (dense : 98*q^2 ≤ 100*(∑ y ∈ S, (partners G q T y).card)) :
    1000*(S \ typical G q S T).card ≤ 88*q ∧
    892*q ≤ 1000*(typical G q S T).card := by
  let D := S \ typical G q S T
  have le (y) (hy : y ∈ S) : 4*(partners G q T y).card +
      (if y ∈ D then q else 0) ≤ 4*q := by
    split
    · rename_i hd
      have : ¬ 3*q ≤ 4*(partners G q T y).card :=
        fun h => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨hy,h⟩)
      omega
    · have := partners_le G q T y
      omega
  have h := sum_le_sum le
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (show D ⊆ S from sdiff_subset), sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at h
  have hp : 0 < q := by omega
  have small : 1000*D.card ≤ 88*q := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h, dense, Nat.mul_le_mul_right q size]
  have large : 980*q ≤ 1000*S.card := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h, dense, Nat.zero_le (D.card*q)]
  have eq : D.card + (typical G q S T).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨small, by omega⟩

private theorem typical_twin {S T : Finset (Fin n)} {y : Fin n}
    (hq : 1000 ≤ q) (hy : y ∈ typical G q S T) :
    ∃ w ∈ T, ∃ i, Twin G q i y w := by
  have h := (mem_filter.mp hy).2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (partners G q T y).card by omega)
  exact ⟨w, mem_filter.mp hw⟩

/-- Two typical light vertices on one side have enough common
partners for the single-high-miss argument. -/
theorem typical_light {T J : Finset (Fin n)} (free : Sparse G 2)
    (hq : 1000 ≤ q) (size : 1000*T.card ≤ 1002*q)
    (deg : ∀ y ∈ J, 3*q ≤ 4*(partners G q T y).card)
    (light : ∀ y ∈ J, (highMiss G q y).card ≤ 1) :
    (∀ y ∈ J, G.degree y = q ∧ (highMiss G q y).card ≤ 1) ∧
    (∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z)) := by
  have full (y) (hy : y ∈ J) : G.degree y = q := by
    obtain ⟨_,_,_,hi⟩ := typical_twin G q (S := J) (T := T) hq (mem_filter.mpr ⟨hy,deg y hy⟩)
    exact hi.deg_left
  refine ⟨fun y hy => ⟨full y hy, light y hy⟩, ?_⟩
  intro y hy z hz ne
  have common : 2 ≤ (partners G q T y ∩ partners G q T z).card := by
    have sub : partners G q T y ∪ partners G q T z ⊆ T :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card sub
    have := card_union_add_card_inter (partners G q T y) (partners G q T z)
    have := deg y hy
    have := deg z hz
    omega
  apply light_pair free (full z hz) ne (light z hz) common
  intro w hw
  obtain ⟨a,b⟩ := mem_inter.mp hw
  obtain ⟨i,hi⟩ := (mem_filter.mp b).2
  exact ⟨hi.ne.symm, (mem_filter.mp a).2, i, hi.right.symm, hi.left.symm⟩

/-- On the opposite side of a heavy endpoint, very few of its
partners can also be both heavy and typical. -/
theorem heavy_partner_bound (free : Sparse G 2) (hn : n = q^2+q) (hq : 1000 ≤ q)
    (hm : ∀ v, 500*u G v ≤ (q:ℤ)^2)
    {S T A : Finset (Fin n)} (hd : Disjoint S T) {y : Fin n}
    (hy : y ∈ typical G q S T) (heavy : 2 ≤ (highMiss G q y).card)
    (sub : A ⊆ partners G q T y)
    (good : ∀ w ∈ A, 3*q ≤ 4*(partners G q S w).card)
    (bad : ∀ w ∈ A, 2 ≤ (highMiss G q w).card) :
    1000*A.card ≤ 3*q := by
  obtain ⟨w,_,i,hi⟩ := typical_twin G q hq hy
  obtain ⟨v,hv,-⟩ := hi.heavy_common free hn heavy
  have pair : (A : Set (Fin n)).PairwiseDisjoint (partnerRows G q S) := by
    intro a _ b hb ne
    apply disjoint_left.mpr
    intro j hja hjb
    obtain ⟨x,hx,hax⟩ := (mem_filter.mp hja).2
    obtain ⟨z,_,hbz⟩ := (mem_filter.mp hjb).2
    have hbx : b ≠ x := fun eq =>
      disjoint_left.mp hd (eq.symm ▸ hx) (mem_filter.mp (sub hb)).1
    have := hax.rest b hbz.left ne.symm hbx
    have := hbz.deg_left
    omega
  let R := A.biUnion (partnerRows G q S)
  have lower : A.card * (3*q) ≤ 4*R.card := by
    have h (a) (ha : a ∈ A) : 3*q ≤ 4*(partnerRows G q S a).card :=
      (good a ha).trans (Nat.mul_le_mul_left _ (partners_le_rows G q S a))
    unfold R
    rw [card_biUnion pair]
    simpa only [sum_const, smul_eq_mul, ← mul_sum] using sum_le_sum h
  have all (j) (hj : j ∈ R) : U G v j = 1 := by
    obtain ⟨a,ha,hja⟩ := mem_biUnion.mp hj
    obtain ⟨k,hk⟩ := (mem_filter.mp (sub ha)).2
    obtain ⟨x,_,hax⟩ := (mem_filter.mp hja).2
    obtain ⟨b,hb,-⟩ := hax.unique_miss free hn
    have he := hk.swap.heavy_miss_eq free hn (bad a ha) hax (hv k a hk) hb
    rw [U_symm, he, hb]
  have upper : (R.card : ℤ) ≤ u G v := by
    have h := sum_le_univ_sum_of_nonneg (s := R) (fun j => U_nonneg G v j)
    rw [sum_congr rfl all] at h
    simpa [u] using h
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  zify at lower ⊢
  linarith only [lower, upper, hm v, sq_nonneg (q:ℤ)]

/-- A dense set of auxiliary edges yields a large set of light
degree-q vertices with pairwise disjoint open neighborhoods. -/
theorem light_select (free : Sparse G 2) (hn : n = q^2+q) (hq : 1000 ≤ q)
    {S T : Finset (Fin n)} (hd : Disjoint S T)
    (hs : 1000*S.card ≤ 1002*q) (ht : 1000*T.card ≤ 1002*q)
    (hm : ∀ v, 500*u G v ≤ (q:ℤ)^2)
    (dense : 100*(∑ y ∈ S, (T.filter fun w => ∃ i, Twin G q i y w).card) ≥ 98*q^2) :
    ∃ J : Finset (Fin n), q ≤ 1000*J.card ∧
      (∀ y ∈ J, G.degree y = q ∧ (highMiss G q y).card ≤ 1) ∧
      (∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z)) := by
  have hden : 98*q^2 ≤ 100*(∑ y ∈ S, (partners G q T y).card) := dense
  obtain ⟨-,many⟩ := typical_many G q hq hs hden
  by_cases light : ∀ y ∈ typical G q S T, (highMiss G q y).card ≤ 1
  · refine ⟨typical G q S T, by omega, typical_light G q free hq ht ?_ light⟩
    exact fun _ hy => (mem_filter.mp hy).2
  push Not at light
  obtain ⟨y,hy,heavy⟩ := light
  rw [transpose_partners] at hden
  obtain ⟨few,-⟩ := typical_many G q hq ht hden
  let A := (partners G q T y ∩ typical G q T S).filter
    fun w => 2 ≤ (highMiss G q w).card
  let J := (typical G q T S).filter fun w => (highMiss G q w).card ≤ 1
  have small : 1000*A.card ≤ 3*q := by
    apply heavy_partner_bound G q free hn hq hm hd hy heavy
    · exact fun _ ha => (mem_inter.mp (mem_filter.mp ha).1).1
    · exact fun _ ha => (mem_filter.mp (mem_inter.mp (mem_filter.mp ha).1).2).2
    · exact fun _ ha => (mem_filter.mp ha).2
  have sub : partners G q T y ⊆ (T \ typical G q T S) ∪ (A ∪ J) := by
    intro w hw
    by_cases h : w ∈ typical G q T S
    · apply mem_union_right
      by_cases l : (highMiss G q w).card ≤ 1
      · exact mem_union_right _ (mem_filter.mpr ⟨h,l⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hw,h⟩,by omega⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hw).1,h⟩)
  have card := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le A J) _))
  have dy := (mem_filter.mp hy).2
  refine ⟨J, by omega, typical_light G q free hq hs ?_ ?_⟩
  · exact fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).2
  · exact fun _ hj => (mem_filter.mp hj).2

#print axioms transpose_partners
#print axioms partners_le
#print axioms typical_many
#print axioms typical_light
#print axioms heavy_partner_bound
#print axioms light_select

end
end Erdos614.Odd.Cover
