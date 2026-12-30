module

public import VertexTrace

/-!
# The one-vertex recurrence at k = 2

The old open neighborhoods of vertices chosen for S must be pairwise
disjoint. This local test is valid even when the old graph itself is
inadmissible. It tests only the forbidden sets using the new vertex.
-/

public section
namespace Erdos614
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))

/-- Each old vertex can have at most one neighbor in the proposed S. -/
theorem trace_two_iff : TraceOK G 2 S ↔ ∀ x, countAt G S x ≤ 1 := by
  constructor
  · intro h x
    rw [countAt_filter]
    apply card_le_one.mpr
    intro y hy z hz
    by_contra hyz
    obtain ⟨hys,hxy⟩ := mem_filter.mp hy
    obtain ⟨hzs,hxz⟩ := mem_filter.mp hz
    let T : Finset (Fin n) := {x,y,z}
    have cT : T.card = 2+1 := by
      rw [show T = insert x {y,z} from rfl, card_insert_of_notMem (by simp [hxy.ne,hxz.ne]),
        card_pair hyz]
    have hxT : x ∈ T := by simp [T]
    have hyT : y ∈ T := by simp [T]
    have hzT : z ∈ T := by simp [T]
    have two : 1 < countAt G T x := by
      rw [countAt_filter]
      exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hyT,hxy⟩,z,mem_filter.mpr ⟨hzT,hxz⟩,hyz⟩
    rcases h T cT with ⟨u,hu,hu0⟩|⟨u,hu,hu1,hus⟩|hle
    · simp only [T,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · omega
      · rw [countAt_filter,card_eq_zero,filter_eq_empty_iff] at hu0
        exact hu0 hxT hxy.symm
      · rw [countAt_filter,card_eq_zero,filter_eq_empty_iff] at hu0
        exact hu0 hxT hxz.symm
    · simp only [T,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · omega
      · exact hus hys
      · exact hus hzs
    · exact hyz (card_le_one.mp hle y (mem_inter.mpr ⟨hyT,hys⟩) z (mem_inter.mpr ⟨hzT,hzs⟩))
  · intro h T cT
    by_contra! bad
    obtain ⟨noIso,noMiss,many⟩ := bad
    have single : (T \ S).card ≤ 1 := by
      have := card_sdiff_add_card_inter T S
      omega
    -- A vertex outside S sees only S inside T, so cannot have degree two.
    have sub : T ⊆ S := by
      intro x hx
      by_contra hxs
      have le : countAt G T x ≤ countAt G S x := by
        rw [countAt_filter,countAt_filter]
        apply card_le_card
        intro y hy
        obtain ⟨hyt,hxy⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨?_,hxy⟩
        by_contra hys
        exact hxy.ne (card_le_one.mp single x (mem_sdiff.mpr ⟨hx,hxs⟩)
          y (mem_sdiff.mpr ⟨hyt,hys⟩))
      have h0 := noIso x hx
      exact hxs (noMiss x hx (by have := h x; omega))
    -- All three old vertices would now have degree one.
    have odd : mass G T = 3 := by
      have one (x) (hx : x ∈ T) : countAt G T x = 1 := by
        have h0 := noIso x hx
        have h1 := (countAt_mono G sub x).trans (h x)
        omega
      unfold mass
      rw [sum_const_nat one,cT]
    rw [mass_eq_twice] at odd
    omega

theorem trace_two_disjoint_iff : TraceOK G 2 S ↔
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v) := by
  rw [trace_two_iff]
  constructor
  · intro h u hu v hv huv
    apply Set.disjoint_left.mpr
    intro x hux hvx
    have hx := h x
    rw [countAt_filter] at hx
    exact huv (card_le_one.mp hx u (mem_filter.mpr ⟨hu,(show G.Adj u x from hux).symm⟩)
      v (mem_filter.mpr ⟨hv,(show G.Adj v x from hvx).symm⟩))
  · intro h x
    rw [countAt_filter]
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hus,hxu⟩ := mem_filter.mp hu
    obtain ⟨hvs,hxv⟩ := mem_filter.mp hv
    by_contra huv
    exact Set.disjoint_left.mp (h u hus v hvs huv) hxu.symm hxv.symm

/-- Double-count incidences with a selected endpoint. -/
theorem trace_two_degree_sum (h : TraceOK G 2 S) : ∑ x ∈ S, G.degree x ≤ n := by
  calc
    ∑ x ∈ S, G.degree x = ∑ x ∈ S, countAt G univ x := by
      apply sum_congr rfl
      intro x _
      rw [countAt_filter,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
    _ = ∑ y, countAt G S y := by
      unfold countAt
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [G.adj_comm x y]
    _ ≤ ∑ _y : Fin n, 1 := sum_le_sum fun y _ => (trace_two_iff G S).mp h y
    _ = n := by simp

theorem trace_two_card_mul_le (h : TraceOK G 2 S) (δ : ℕ)
    (hδ : ∀ x ∈ S, δ ≤ G.degree x) : S.card * δ ≤ n := by
  have lower : ∑ _x ∈ S, δ ≤ ∑ x ∈ S, G.degree x := sum_le_sum hδ
  rw [sum_const,smul_eq_mul] at lower
  exact lower.trans (trace_two_degree_sum G S h)

#print axioms Erdos614.trace_two_iff
#print axioms Erdos614.trace_two_disjoint_iff
#print axioms Erdos614.trace_two_degree_sum
#print axioms Erdos614.trace_two_card_mul_le
end Erdos614
