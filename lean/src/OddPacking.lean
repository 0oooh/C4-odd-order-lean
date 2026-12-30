module

public import OddIdentity
public import OddTransfer

/-!
# Low neighbors of complete rows

In a graph on q²+q vertices with degree cap q+1 and no four-cycle,
each complete row sees one low vertex. Their low neighbors form the
set P in Section 3 of the odd-order argument. The bound at plane
order is a hypothesis only for the upper bound on the size of P.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical
noncomputable section

variable {n q : ℕ} {G : SimpleGraph (Fin n)}

theorem U_zero_iff {i j : Fin n} (hne : i ≠ j) :
    U G i j = 0 ↔ ∃ z, G.Adj i z ∧ G.Adj j z := by
  have he : 0 < Witness.paths G i j ↔ ∃ z, G.Adj i z ∧ G.Adj j z := by
    rw [Witness.paths, Fintype.card_pos_iff]
    exact ⟨fun ⟨z⟩ => ⟨z, G.mem_commonNeighbors.mp z.prop⟩,
      fun ⟨z,hz⟩ => ⟨⟨z, G.mem_commonNeighbors.mpr hz⟩⟩⟩
  rw [← he]
  simp only [U, Matrix.of_apply, Witness.miss, Witness.slot, ite_eq_right hne]
  omega

theorem mem_completeRows_iff {i : Fin n} :
    i ∈ completeRows G q ↔ G.degree i = q+1 ∧ u G i = 0 := by
  simp only [completeRows, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h j hne => ?_⟩
  · apply sum_eq_zero
    intro j _
    by_cases he : i = j
    · rw [he, U_diag]
    exact (U_zero_iff he).mpr (h j he)
  · apply (U_zero_iff hne).mp
    have hb : U G i j ≤ u G i :=
      single_le_sum (f := U G i) (fun _ _ => U_nonneg G i _) (mem_univ j)
    exact le_antisymm (hb.trans_eq h) (U_nonneg G i j)

/-- The set L ∩ N(C), with C the complete rows. -/
def P (G : SimpleGraph (Fin n)) (q : ℕ) : Finset (Fin n) :=
  univ.filter fun x => G.degree x ≤ q ∧ ∃ i ∈ completeRows G q, G.Adj i x

theorem mem_P {x : Fin n} : x ∈ P G q ↔
    G.degree x ≤ q ∧ ∃ i ∈ completeRows G q, G.Adj i x := by
  simp [P]

theorem delta_nonneg (cap : ∀ x, G.degree x ≤ q+1) (x : Fin n) :
    0 ≤ delta G q x := by
  unfold delta
  have := cap x
  omega

theorem complete_sum (free : Sparse G 2) (hn : n = q^2+q) {i : Fin n}
    (hi : i ∈ completeRows G q) :
    (∑ x ∈ G.neighborFinset i, delta G q x) = 1 := by
  obtain ⟨hd,hu⟩ := mem_completeRows_iff.mp hi
  have e := row G q free (by simpa [pow_two] using hn) i
  have hd' : delta G q i = 0 := by unfold delta; omega
  rw [hu, hd', mul_zero] at e
  omega

theorem single_of_low (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) {i x : Fin n}
    (hi : i ∈ completeRows G q) (hix : G.Adj i x) (hx : G.degree x ≤ q) :
    G.degree x = q ∧ Witness.Single G q i x := by
  have hm := (G.mem_neighborFinset i x).mpr hix
  have hs := complete_sum free hn hi
  rw [← add_sum_erase _ _ hm] at hs
  have h0 : 0 ≤ ∑ y ∈ (G.neighborFinset i).erase x, delta G q y :=
    sum_nonneg fun _ _ => delta_nonneg cap _
  have hd : 1 ≤ delta G q x := by unfold delta; omega
  refine ⟨?_, (mem_completeRows_iff.mp hi).1, hix, ?_⟩
  · have hx' : delta G q x = 1 := by omega
    unfold delta at hx'
    omega
  intro y hy
  have he := single_le_sum (f := delta G q) (fun z _ => delta_nonneg cap z) hy
  have hy0 := delta_nonneg cap y
  have hy' : delta G q y = 0 := by omega
  unfold delta at hy'
  omega

theorem complete_unique_low (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) {i : Fin n} (hi : i ∈ completeRows G q) :
    ∃! x, G.Adj i x ∧ G.degree x ≤ q := by
  have h : ∃ x, G.Adj i x ∧ G.degree x ≤ q := by
    by_contra! he
    have hs : (∑ x ∈ G.neighborFinset i, delta G q x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have := he x ((G.mem_neighborFinset i x).mp hx)
      have := cap x
      unfold delta
      omega
    rw [complete_sum free hn hi] at hs
    contradiction
  obtain ⟨x,hix,hx⟩ := h
  refine ⟨x, ⟨hix, hx⟩, fun y hy => ?_⟩
  by_contra hne
  have := (single_of_low free hn cap hi hix hx).2.rest y
    (mem_erase.mpr ⟨hne, (G.mem_neighborFinset i y).mpr hy.1⟩)
  omega

theorem P_degree (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) {x : Fin n} (hx : x ∈ P G q) : G.degree x = q := by
  obtain ⟨hd,i,hi,hix⟩ := mem_P.mp hx
  exact (single_of_low free hn cap hi hix hd).1

theorem P_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) :
    ∀ x ∈ P G q, ∀ y ∈ P G q, x ≠ y → Disjoint (G.neighborSet x) (G.neighborSet y) := by
  intro x hx y hy hne
  obtain ⟨hd,a,ha,hax⟩ := mem_P.mp hx
  obtain ⟨he,b,hb,hby⟩ := mem_P.mp hy
  have hx' := (single_of_low free hn cap ha hax hd).2
  have hy' := (single_of_low free hn cap hb hby he).2
  apply Witness.disjoint free (by rw [hn,pow_two]) hx' hy'
  · intro hay
    have := hx'.rest y (mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset a y).mpr hay⟩)
    omega
  · have hz := (mem_completeRows_iff.mp hb).2
    have he' : U G b a ≤ u G b :=
      single_le_sum (f := U G b) (fun _ _ => U_nonneg G b _) (mem_univ a)
    rw [hz] at he'
    simp only [U, Matrix.of_apply, Witness.miss] at he'
    have := Witness.bound free b a
    omega

theorem P_covers (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) {i : Fin n} (hi : i ∈ completeRows G q) :
    ∃ x ∈ P G q, G.Adj i x := by
  obtain ⟨x,hix,hx⟩ := (complete_unique_low free hn cap hi).exists
  exact ⟨x, mem_P.mpr ⟨hx, i, hi, hix⟩, hix⟩

/-- Distinct members of P miss each other. -/
theorem P_miss (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) {x y : Fin n} (hx : x ∈ P G q) (hy : y ∈ P G q)
    (hne : x ≠ y) : U G x y = 1 := by
  have he : U G x y ≠ 0 := by
    intro h
    obtain ⟨z,hxz,hyz⟩ := (U_zero_iff hne).mp h
    exact Set.disjoint_left.mp (P_disjoint free hn cap x hx y hy hne)
      (show z ∈ G.neighborSet x from hxz) hyz
  simp only [U, Matrix.of_apply, Witness.miss] at he ⊢
  omega

/-- No member of P misses a full-degree vertex. -/
theorem P_no_high_miss (free : Sparse G 2) {x j : Fin n}
    (hx : x ∈ P G q) (hj : G.degree j = q+1) : U G x j = 0 := by
  obtain ⟨_,i,hi,hix⟩ := mem_P.mp hx
  obtain ⟨hd,hu⟩ := mem_completeRows_iff.mp hi
  exact zero_row_neighbor G q free hu (by unfold delta; rw [hj,hd]) hix

/-- The first bound in (P), stated without division. -/
theorem completeRows_le (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) :
    (completeRows G q).card ≤ (P G q).card * q := by
  have hsub : completeRows G q ⊆ (P G q).biUnion (fun x => G.neighborFinset x) := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := P_covers free hn cap hi
    exact mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x i).mpr hix.symm⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact (sum_const_nat fun x hx =>
    (G.card_neighborFinset_eq_degree x).trans (P_degree free hn cap hx)).le

/-- Incidence counting for any set of mutually disjoint neighborhoods. -/
theorem disjoint_total (cap : ∀ x, G.degree x ≤ q+1) {D : Finset (Fin n)}
    (hd : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (G.neighborSet x) (G.neighborSet y)) :
    (∑ x ∈ D, ∑ v ∈ G.neighborFinset x, delta G q v) ≤ W G q := by
  have hf : (D : Set (Fin n)).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (hd x hx y hy hne)
      ((G.mem_neighborFinset x z).mp hz) ((G.mem_neighborFinset y z).mp hz')
  rw [← sum_biUnion hf, ← sum_delta]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => delta_nonneg cap v

theorem P_total (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) :
    (∑ x ∈ P G q, ∑ v ∈ G.neighborFinset x, delta G q v) ≤ W G q :=
  disjoint_total cap (P_disjoint free hn cap)

/-- A finite version of the choice minimizing σ among P. -/
theorem P_min (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) (hc : (completeRows G q).Nonempty) :
    ∃ x ∈ P G q, ((P G q).card : ℤ) * (∑ v ∈ G.neighborFinset x, delta G q v) ≤ W G q := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨y,hy,_⟩ := P_covers free hn cap hi
  obtain ⟨x,hx,hmin⟩ := exists_min_image (P G q)
    (fun y => ∑ v ∈ G.neighborFinset y, delta G q v) ⟨y,hy⟩
  refine ⟨x,hx,le_trans ?_ (P_total free hn cap)⟩
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => hmin z hz

/-- Whenever P already meets the size requirement it covers all complete rows. -/
theorem P_packing {B L : ℕ} (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ x, G.degree x ≤ q+1) (hm : q ≤ (P G q).card + B)
    (hc : L*q ≤ (completeRows G q).card) : Packing G q B L (P G q) := by
  refine ⟨P_disjoint free hn cap, fun _ hx => (mem_P.mp hx).1, hm, ?_⟩
  exact hc.trans (card_le_card fun _ hi => mem_filter.mpr ⟨hi, P_covers free hn cap hi⟩)

/-- The upper bound in (P) that uses the plane-order edge bound. -/
theorem P_deficit (bound : PlaneBound q) {F : SimpleGraph (Fin (q^2+q))}
    (free : Sparse F 2) (cap : ∀ x, F.degree x ≤ q+1) :
    2 * ((P F q).card : ℤ) ≤ W F q := by
  have hf := (sparse_extendVertex_iff F 2 (P F q)).mpr
    ⟨free, (trace_two_disjoint_iff F (P F q)).mpr (P_disjoint free rfl cap)⟩
  have he := bound _ hf
  rw [extendVertex_edges] at he
  have hw : W F q = ((q*(q+1)^2 : ℕ) : ℤ) - 2 * F.edgeFinset.card := by
    unfold W
    push_cast
    ring
  rw [hw]
  omega

/-- The three bounds in (P) together. -/
theorem P_bounds (bound : PlaneBound q) {F : SimpleGraph (Fin (q^2+q))}
    (free : Sparse F 2) (cap : ∀ x, F.degree x ≤ q+1) (hw : W F q ≤ 2 * (q : ℤ)) :
    (completeRows F q).card ≤ (P F q).card * q ∧
    2 * ((P F q).card : ℤ) ≤ W F q ∧ (P F q).card ≤ q ∧
    (∑ x ∈ P F q, ∑ v ∈ F.neighborFinset x, delta F q v) ≤ W F q := by
  have hp := P_deficit bound free cap
  exact ⟨completeRows_le free rfl cap, hp, by omega, P_total free rfl cap⟩

#print axioms U_zero_iff
#print axioms mem_completeRows_iff
#print axioms complete_unique_low
#print axioms P_degree
#print axioms P_disjoint
#print axioms P_miss
#print axioms P_no_high_miss
#print axioms completeRows_le
#print axioms P_total
#print axioms P_min
#print axioms P_packing
#print axioms P_deficit
#print axioms P_bounds

end
end Erdos614.Odd
