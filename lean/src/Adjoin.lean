module

public import TraceTwo

/-!
# Adjoining one vertex in the four-cycle case of Erdős 614

The larger-order edge bound and the hypotheses producing the covered
set are explicit inputs. The extension and the resulting deficit
calculation use only the local trace test and incidence counting.
-/

public section
namespace Erdos614.Adjoin
open Finset
open scoped Classical

/-- Adjoin a vertex with neighborhood S and apply any edge bound valid
at the next order. -/
theorem edge_bound {n M : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hM : ∀ H : SimpleGraph (Fin (n+1)), Sparse H 2 → H.edgeFinset.card ≤ M)
    (hG : Sparse G 2)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v)) :
    G.edgeFinset.card + S.card ≤ M := by
  rw [← extendVertex_edges G S]
  apply hM
  exact (sparse_extendVertex_iff G 2 S).mpr ⟨hG, (trace_two_disjoint_iff G S).mpr hS⟩

/-- If the chosen degree-q vertices cover C, the one-vertex bound gives
twice the size of S in deficit and hence a lower bound in terms of q. -/
theorem deficit_bound {q M W : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    {S C : Finset (Fin (q^2+q))}
    (hM : ∀ H : SimpleGraph (Fin (q^2+q+1)), Sparse H 2 → H.edgeFinset.card ≤ M)
    (hmax : 2*M ≤ q*(q+1)^2)
    (hG : Sparse G 2)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (G.neighborSet u) (G.neighborSet v))
    (hd : ∀ x ∈ S, G.degree x = q)
    (hcover : C ⊆ S.biUnion (fun x => G.neighborFinset x))
    (hC : 2*q*(q+1) ≤ C.card + (q+2)*W)
    (hW : W + 2*G.edgeFinset.card = q*(q+1)^2) :
    4*q*(q+1) ≤ (3*q+4)*W := by
  have hs : 2*S.card ≤ W := by
    have := edge_bound hM hG hS
    omega
  have hc : C.card ≤ S.card*q := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    exact (sum_const_nat fun x hx => (G.card_neighborFinset_eq_degree x).trans (hd x hx)).le
  nlinarith only [hC, hc, Nat.mul_le_mul_right q hs]

#print axioms Erdos614.Adjoin.edge_bound
#print axioms Erdos614.Adjoin.deficit_bound
end Erdos614.Adjoin
