module
public import OddTransfer

/-!
# Quantifier order in the one-deletion argument

A sequence of counterexamples may be thinned before choosing the
constant B. Only after B is known do we request many complete rows.
The graph-theoretic hypotheses below are open proof obligations.
-/
@[expose] public section
namespace Erdos614.Odd
open SimpleGraph
open scoped Classical

def Target (q : ℕ) : Prop :=
  2 * extremalNumber (q^2+q) (cycleGraph 4) + 2*q ≤ q*(q+1)^2

theorem target_iff (q : ℕ) :
    Target q ↔ ∀ G : SimpleGraph (Fin (q^2+q)), Sparse G 2 →
      2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  unfold Target
  constructor
  · intro h G hs
    have card := card_edgeFinset_le_extremalNumber ((sparse_two_iff G).mp hs)
    rw [Fintype.card_fin] at card
    omega
  intro h
  have hn : cycleGraph 4 ≠ ⊥ := by
    intro he
    have ha : (cycleGraph 4).Adj 0 1 := by decide
    rw [he] at ha
    exact ha
  obtain ⟨G,inst,hg⟩ := exists_isExtremal_free (V := Fin (q^2+q)) hn
  have eq := card_edgeFinset_of_isExtremal_free hg
  rw [Fintype.card_fin] at eq
  have he := h G ((sparse_two_iff G).mpr hg.1)
  rw [← eq]
  convert he using 3
  congr 2
  exact Subsingleton.elim _ _

/-- An arbitrarily large odd failure is available. -/
def Failures : Prop :=
  ∀ Q : ℕ, ∃ q ≥ Q, q%2 = 1 ∧ ∃ G : SimpleGraph (Fin (q^2+q)),
    Sparse G 2 ∧ q*(q+1)^2 < 2*G.edgeFinset.card + 2*q

/-- A precise subsequence formulation of the needed extraction.
The constant B must be chosen independently of L and Q. -/
def Extraction : Prop :=
  Failures → ∃ B : ℕ, ∀ L Q : ℕ, ∃ q ≥ Q, q%2 = 1 ∧
    ∃ G : SimpleGraph (Fin (q^2+q)), Sparse G 2 ∧
      q*(q+1)^2 < 2*G.edgeFinset.card + 2*q ∧ (∀ x, G.degree x ≤ q+1) ∧
      ∃ D, Packing G q B L D

/-- The form of the completion lemma needed for the transfer. -/
def Stability : Prop :=
  ∀ B : ℕ, ∃ L Q : ℕ, ∀ q ≥ Q, q%2 = 1 → PlaneMin q B L

theorem eventual_upper_of_inputs
    (furedi : ∃ Q : ℕ, ∀ q ≥ Q, PlaneBound q)
    (extract : Extraction) (stability : Stability) :
    ∃ Q : ℕ, ∀ q ≥ Q, q%2 = 1 → Target q := by
  by_contra! h
  have bad : Failures := by
    intro Q
    obtain ⟨q,hq,odd,fail⟩ := h Q
    rw [target_iff] at fail
    push Not at fail
    exact ⟨q,hq,odd,fail⟩
  obtain ⟨Q₀,h₀⟩ := furedi
  obtain ⟨B,hB⟩ := extract bad
  obtain ⟨L,Q₁,h₁⟩ := stability B
  obtain ⟨q,hq,odd,G,free,high,cap,D,pack⟩ := hB L (max Q₀ Q₁)
  exact (not_lt_of_ge (transfer (h₀ q (le_of_max_le_left hq))
    (h₁ q (le_of_max_le_right hq) odd) free cap pack)) high

#print axioms Erdos614.Odd.target_iff
#print axioms Erdos614.Odd.eventual_upper_of_inputs

end Erdos614.Odd
