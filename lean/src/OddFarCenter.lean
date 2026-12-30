module

public import OddLightSelect
public import OddLightPacking
public import OddSingleMiss

/-!
# Restarting the far branch at a light center

The disjoint neighborhoods of a large set J have combined deficiency
at most W. A vertex of minimum neighborhood deficiency is a center
whose selected set contains J and whose loss budget is bounded.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- When P is large, it can serve as the light set directly. -/
theorem P_light (free : Sparse G 2) (hn : n = q^2+q) (cap : ∀ i, G.degree i ≤ q+1) :
    ∀ y ∈ P G q, G.degree y = q ∧ (highMiss G q y).card ≤ 1 := by
  intro y hy
  have empty : highMiss G q y = ∅ :=
    filter_eq_empty_iff.mpr fun _ _ h => h.2 (P_no_high_miss free hy h.1)
  exact ⟨P_degree free hn cap hy, by simp [empty]⟩

private theorem center_budget (hq : 10^12 ≤ q) {s : ℤ} (hs : s ≤ 2000) :
    (2*(q:ℤ)+1)*s + 5*q+2 < ((6007000000000:ℤ)+1)*((q/10^9 : ℕ)+1 : ℤ) := by
  have small := mul_le_mul_of_nonneg_left hs (show (0:ℤ) ≤ 2*(q:ℤ)+1 by positivity)
  have div : q < 10^9 * (q/10^9+1) := by
    have := Nat.div_add_mod q (10^9)
    have := Nat.mod_lt q (show 0 < 10^9 by decide)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Select a center in J using the same bound in the P and auxiliary cases. -/
theorem far_center (free : Sparse G 2) (hn : n = q^2+q) (hq : 10^12 ≤ q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    {J : Finset (Fin n)} (size : q ≤ 1000*J.card)
    (light : ∀ y ∈ J, G.degree y = q ∧ (highMiss G q y).card ≤ 1)
    (disj : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z)) :
    ∃ x ∈ J, J ⊆ selected G q x ∧ q ≤ (selected G q x).card+1 ∧
      (2*(q:ℤ)+1)*sigma G q x + 5*q+2 <
        ((6007000000000:ℤ)+1)*((q/10^9 : ℕ)+1 : ℤ) := by
  have pos : 0 < J.card := by omega
  obtain ⟨x,hx,least⟩ := exists_min_image J (sigma G q) (card_pos.mp pos)
  have avg : (J.card:ℤ) * sigma G q x ≤ 2*(q:ℤ) := by
    refine le_trans ?_ ((disjoint_total cap disj).trans hw)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => least y hy
  have hs : sigma G q x ≤ 2000 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < J.card by exact_mod_cast pos)
    omega
  refine ⟨x,hx,?_,?_,center_budget q hq hs⟩
  · intro y hy
    by_cases he : x = y
    · subst y
      exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (light y hy).1.le, ?_⟩)
    intro h
    obtain ⟨a,hxa,hya⟩ := (U_zero_iff he).mp h
    exact Set.disjoint_left.mp (disj x hx y hy he) (show a ∈ G.neighborSet x from hxa) hya
  · obtain ⟨dx,one⟩ := light x hx
    have eq := selected_size G q free hn cap dx
    have h0 : 0 ≤ sigma G q x := sum_nonneg fun y _ => delta_nonneg cap y
    omega

#print axioms P_light
#print axioms far_center

end Erdos614.Odd.Cover
