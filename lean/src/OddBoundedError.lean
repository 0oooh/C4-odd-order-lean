module
public import OddLargeRows

/-!
# An unconditional additive-constant upper bound at one deletion

For odd q ≥ 10^21 we get the target up to 5.5 · 10^18 edges.
The error is independent of q. For odd q ≥ 10^100 the later
module OddExactUpper removes this additive error.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset SimpleGraph
open scoped Classical

variable {q : ℕ}

/-- A strict violation has bounded excess by the complete-row identity. -/
theorem excess_constant {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2=1) (hq : 10^21 ≤ q)
    (high : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    2*(q:ℤ) - W G q < 11*10^18 + 2 := by
  have few : (completeRows G q).card < 11*10^18*q := by
    by_contra! big
    exact (not_lt_of_ge (large_rows_bound free odd hq big)) high
  have cap := odd_degree_cap G q free rfl odd (by omega) high
  have id := profile_identity G q free rfl cap
  obtain ⟨s,r,d,e⟩ := profile_costs G q cap
  zify at few
  by_contra! hh
  have growth := mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ q+2 by positivity)
  linarith only [few,id,s,r,d,e,growth]

theorem graph_bound {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2=1) (hq : 10^21 ≤ q) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 + 11*10^18 := by
  rcases le_or_gt (2*G.edgeFinset.card + 2*q) (q*(q+1)^2) with ok|high
  · exact ok.trans (Nat.le_add_right _ _)
  have h := excess_constant free odd hq high
  have he : W G q = ((q*(q+1)^2:ℕ):ℤ) - 2*G.edgeFinset.card := by
    unfold W
    push_cast
    ring
  rw [he] at h
  obtain ⟨m,hm⟩ := plane_parity q
  omega

/-- The order and cycle use Mathlib's extremal number directly. -/
theorem one_below (odd : q%2=1) (hq : 10^21 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) + q ≤ q*(q+1)^2/2 + 5500000000000000000 := by
  have hn : cycleGraph 4 ≠ ⊥ := by
    intro he
    have ha : (cycleGraph 4).Adj 0 1 := by decide
    rw [he] at ha
    exact ha
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (q^2+q)) hn
  have eq := card_edgeFinset_of_isExtremal_free hg
  rw [Fintype.card_fin] at eq
  have h := graph_bound ((sparse_two_iff G).mpr hg.1) odd hq
  suffices h0 : 2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 + 11*10^18 by omega
  convert h using 3
  congr 2
  exact Subsingleton.elim _ _

/-- Return to the original induced-degree formulation of problem 614. -/
theorem induced_lower (odd : q%2=1) (hq : 10^21 ≤ q)
    (G : SimpleGraph (Fin (q^2+q)))
    (property : ∀ s : Finset (Fin (q^2+q)), s.card = 2+2 →
      ∃ v : s, 2 ≤ (G.induce (s : Set (Fin (q^2+q)))).degree v) :
    (q^2+q).choose 2 + q ≤ G.edgeFinset.card + q*(q+1)^2/2 + 5500000000000000000 := by
  have le := (fixed_two (q^2+q)).2 (show G.edgeFinset.card ∈ _ from ⟨G,rfl,property⟩)
  have h := one_below odd hq
  omega

#print axioms excess_constant
#print axioms graph_bound
#print axioms one_below
#print axioms induced_lower
end Erdos614.Odd
