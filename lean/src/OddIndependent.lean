module
public import OddLocalPlane
public import OddPackingCap

/-!
# Extension using only the local plane-order estimates

Both plane-order bounds needed for the extension follow from retained
complete rows. The asymptotic implication assumes only Extraction.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical
variable {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}

/-- Use the finite thresholds of the completion argument directly. -/
theorem explicit_plane_min (odd : q%2 = 1) (hq : 1000000000000000000000 ≤ q)
    {K : ℕ} (small : 33554432*(1+2*K) ≤ q) :
    PlaneMin q K (10000000000000000000+2*K) := by
  intro F b hf cap rows hb he
  refine Plane.plane_bound F q hf rfl odd cap hq (by omega) ?_ he
  exact (Nat.mul_le_mul_right q (show 10000000000000000000 + 2*b ≤
    10000000000000000000 + 2*K by omega)).trans rows

/-- Add the vertex and use the same complete rows twice. -/
theorem transfer_local {K : ℕ}
    (odd : q%2 = 1) (hq : 1000000000000000000000 ≤ q)
    (small : 33554432*(1+2*K) ≤ q)
    (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {D : Finset (Fin (q^2+q))}
    (pack : Packing G q K (10000000000000000000+2*K) D) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  by_contra! high
  have hf := (sparse_extendVertex_iff G 2 D).mpr
    ⟨free,(trace_two_disjoint_iff G D).mpr pack.disj⟩
  have hc : ∀ x, (extendVertex G D).degree x ≤ q+1 := by
    intro x
    cases x using Fin.cases with
    | zero => rw [new_degree]; exact packing_cap free high cap pack
    | succ x =>
      rw [old_degree]
      split
      · exact Nat.add_le_add_right (pack.low _ (by assumption)) 1
      · rw [add_zero]; exact cap _
  have kept := pack.covered.trans (preserve_rows G D pack.low)
  have many : 10000000000000000000*q ≤ (completeRows (extendVertex G D) q).card :=
    (Nat.mul_le_mul_right q (Nat.le_add_right _ _)).trans kept
  have he := Plane.local_plane_bound (extendVertex G D) hf odd hc hq many
  have eq := extendVertex_edges G D
  obtain ⟨m,em⟩ := plane_parity q
  let b := m - (extendVertex G D).edgeFinset.card
  have eb : 2*(extendVertex G D).edgeFinset.card+2*b = q*(q+1)^2 := by
    unfold b
    omega
  have hb : b ≤ K := by have := pack.many; omega
  have need := explicit_plane_min odd hq small _ b hf hc kept hb eb 0
  rw [new_degree] at need
  omega

theorem upper_from_extraction (extract : Extraction) :
    ∃ Q : ℕ, ∀ q ≥ Q, q%2 = 1 → Target q := by
  by_contra! h
  have bad : Failures := by
    intro Q
    obtain ⟨q,hq,odd,fail⟩ := h Q
    rw [target_iff] at fail
    push Not at fail
    exact ⟨q,hq,odd,fail⟩
  obtain ⟨K,hK⟩ := extract bad
  obtain ⟨r,hr,odd,F,free,high,cap,D,pack⟩ :=
    hK (10000000000000000000+2*K) (max 1000000000000000000000 (33554432*(1+2*K)))
  exact (not_lt_of_ge (transfer_local odd (le_of_max_le_left hr)
    (le_of_max_le_right hr) free cap pack)) high

#print axioms explicit_plane_min
#print axioms transfer_local
#print axioms upper_from_extraction
end Erdos614.Odd
