module

public import OddNearExtract
public import OddFarExtract

/-!
# A finite extraction theorem for large complete-row sets

All constants are independent of q and of the requested coverage A.
The argument applies to either parity once the degree and mass bounds
are known. For an odd violation they follow from the graph hypotheses.
-/

@[expose] public section
namespace Erdos614.Odd
open Finset Cover
open scoped Classical

theorem large_rows_packing {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
    (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^12 ≤ q) {A : ℕ} (enough : (A+10^13)*q ≤ (completeRows G q).card) :
    ∃ D, Packing G q (10^13) A D := by
  by_cases far : 10^5*(2*q-(lowSet G q).card) ≤ q
  · exact far_packing G q free hn cap hw hq far (by decide) enough
  have few : 10^5*(lowSet G q).card + q ≤ 2*10^5*q := by
    norm_num at far ⊢
    omega
  exact near_packing G q free hn (by omega) cap hw (by decide : 1 ≤ 10^5) (by decide) few enough

theorem extract_large {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2 = 1) (hq : 10^12 ≤ q)
    (high : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q)
    {A : ℕ} (enough : (A+10^13)*q ≤ (completeRows G q).card) :
    (∀ i, G.degree i ≤ q+1) ∧ ∃ D, Packing G q (10^13) A D := by
  have cap := odd_degree_cap G q free rfl odd (by omega) high
  exact ⟨cap,large_rows_packing G q free rfl cap (signed_budget G q free rfl high).2.1 hq enough⟩

/-- No asymptotic extraction input or external plane bound occurs here. -/
theorem large_rows_bound {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2 = 1) (hq : 10^21 ≤ q)
    (enough : 11*10^18*q ≤ (completeRows G q).card) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  by_contra! high
  have hc : (10000000000000000000+2*10^13+10^13)*q ≤ (completeRows G q).card :=
    (Nat.mul_le_mul_right q (by decide : 10000000000000000000+2*10^13+10^13 ≤ 11*10^18)).trans enough
  obtain ⟨cap,D,pack⟩ := extract_large free odd (by omega) high hc
  exact (not_lt_of_ge (transfer_local odd (by omega) (by omega) free cap pack)) high

/-- Only the bounded-complete-row case of Section 2 remains. -/
def BoundedCase : Prop :=
  ∃ Q : ℕ, ∀ q ≥ Q, q%2 = 1 → ∀ G : SimpleGraph (Fin (q^2+q)),
    Sparse G 2 → (completeRows G q).card < 11*10^18*q →
      2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2

theorem upper_of_bounded (small : BoundedCase) :
    ∃ Q : ℕ, ∀ q ≥ Q, q%2 = 1 → Target q := by
  obtain ⟨Q,hQ⟩ := small
  refine ⟨max Q (10^21),fun q hq odd => (target_iff q).mpr fun G free => ?_⟩
  rcases lt_or_ge (completeRows G q).card (11*10^18*q) with low|high
  · exact hQ q (le_of_max_le_left hq) odd G free low
  exact large_rows_bound free odd (le_of_max_le_right hq) high

#print axioms large_rows_packing
#print axioms extract_large
#print axioms large_rows_bound
#print axioms upper_of_bounded
end Erdos614.Odd
