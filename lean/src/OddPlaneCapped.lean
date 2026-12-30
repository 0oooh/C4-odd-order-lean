module
public import OddPlaneDense
public import OddPlanePeelCost
public import OddPlanePeel
public import OddPlaneFinish

/-!
# Plane-order bound for capped graphs without any row hypothesis
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical

variable {q : ℕ} (G : SimpleGraph (Fin (q^2+q+1)))

theorem overfull (he : q*(q+1)^2 < 2*G.edgeFinset.card) :
    W G q ≤ (q:ℤ)-1 := by
  have id : W G q + 2*G.edgeFinset.card = ((q*(q+1)^2:ℕ):ℤ)+q+1 := by
    unfold W
    push_cast
    ring
  obtain ⟨m,hm⟩ := plane_parity q
  omega

theorem capped_plane_bound (hf : Sparse G 2) (odd : q%2=1) (hq : 10^100 ≤ q)
    (cap : ∀ i, G.degree i ≤ q+1) :
    2*G.edgeFinset.card ≤ q*(q+1)^2 := by
  rcases le_total (10^19*q) (C G q).card with large|small
  · exact local_plane_bound G hf odd cap (by omega) large
  by_contra! he
  have hw := overfull G he
  have hc : 4194304*(C G q).card ≤ q^2+q+1 := by
    have := Nat.mul_le_mul_left 4194304 small
    linarith only [this,Nat.mul_le_mul_left q hq,Nat.zero_le q]
  have h0 := thin_budget G q hf rfl cap hw ∅
  have hz := thin_outside G q hf rfl cap (by omega) hw hc ∅
  rw [sum_empty, card_empty] at h0 hz
  have ne := (profile_costs G q cap).2.2.2
  obtain ⟨z,d⟩ := dense_cost G q hf rfl cap hq (by omega) small (by omega)
  have peel := thin_peel G q hf rfl cap hq hw hc d
  have rank := rank_peel G q hf cap hq hw z peel
  have hx := no_X_of_rank G q hf rfl cap (by omega) rank
  have sub : L G q ⊆ (R G q)ᶜ := by
    intro i hi
    refine mem_compl.mpr fun h => ?_
    have := (mem_lowSet G q).mp hi
    have := (mem_H G q).mp ((mem_R G q).mp h).1
    omega
  have lo := low_size G q cap
  have inj := restricted_injective G q (rank (L G q) sub (by omega))
  exact thin_contradiction G q hf rfl cap hq hw hc odd hx inj

#print axioms overfull
#print axioms capped_plane_bound
end Erdos614.Odd.Plane
