module
public import OddPlaneCapped
public import OddPlaneExcess
public import OddPlaneDelete

/-!
# Plane order for large odd parameters and the disjoint-neighborhood bound

The first theorem is a restricted version of the classical plane-order
upper bound. It uses the degree conclusion at one deletion, never the
proposed exact edge bound there.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset Plane SimpleGraph
open scoped Classical
variable {q : ℕ}

theorem odd_plane_bound (odd : q%2 = 1) (hq : 10^100 ≤ q) :
    PlaneBound q := by
  intro G hf
  by_contra! he
  have cap := remove_excess G q hf rfl odd (overfull G he)
    (after_delete G hf odd (by omega) he)
  exact (not_lt_of_ge (capped_plane_bound G hf odd hq cap)) he

theorem plane_extremal (odd : q%2 = 1) (hq : 10^100 ≤ q) :
    extremalNumber (q^2+q+1) (cycleGraph 4) ≤ q*(q+1)^2/2 := by
  have hn : cycleGraph 4 ≠ ⊥ := by
    intro he
    have ha : (cycleGraph 4).Adj 0 1 := by decide
    rw [he] at ha
    exact ha
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (q^2+q+1)) hn
  have eq := card_edgeFinset_of_isExtremal_free hg
  rw [Fintype.card_fin] at eq
  have h := odd_plane_bound odd hq G ((sparse_two_iff G).mpr hg.1)
  suffices h0 : 2*G.edgeFinset.card ≤ q*(q+1)^2 by omega
  convert h using 3
  congr 2
  exact Subsingleton.elim _ _

/-- The first inequality of (12) is valid without an excess hypothesis. -/
theorem disjoint_budget (odd : q%2 = 1) (hq : 10^100 ≤ q)
    {G : SimpleGraph (Fin (q^2+q))} (hf : Sparse G 2)
    {S : Finset (Fin (q^2+q))}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (G.neighborSet x) (G.neighborSet y)) :
    2*(S.card:ℤ) ≤ W G q := by
  have ext := (sparse_extendVertex_iff G 2 S).mpr ⟨hf,(trace_two_disjoint_iff G S).mpr hs⟩
  have h := odd_plane_bound odd hq _ ext
  rw [extendVertex_edges] at h
  unfold W
  zify at h
  push_cast
  linarith only [h]

theorem disjoint_lt (odd : q%2 = 1) (hq : 10^100 ≤ q)
    {G : SimpleGraph (Fin (q^2+q))} (hf : Sparse G 2)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q)
    {S : Finset (Fin (q^2+q))}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (G.neighborSet x) (G.neighborSet y)) :
    S.card < q := by
  have := disjoint_budget odd hq hf hs
  have := (signed_budget G q hf rfl he).2.1
  omega

#print axioms odd_plane_bound
#print axioms plane_extremal
#print axioms disjoint_budget
#print axioms disjoint_lt
end Erdos614.Odd
