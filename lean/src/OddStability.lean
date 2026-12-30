module
public import OddGraphSigns
public import OddSignBudget
public import OddFramework

/-!
# Effective plane-order minimum-degree stability

This discharges the Stability hypothesis in the one-deletion transfer.
The constants are sufficient conditions, with no attempt at sharpness.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
variable (K : Matrix ↥(L G q) ↥(L G q) ℝ)

theorem correction_entries (binary : ∀ i j, completed G q K i j = 0 ∨
    completed G q K i j = 1) :
    (∀ i j, K i j = -1 ∨ K i j = 0 ∨ K i j = 1) ∧ (∀ i, 0 ≤ K i i) := by
  have entry (i j : ↥(L G q)) :
      completed G q K i j = (if G.Adj i j then 1 else 0) + K i j := by
    simp only [completed, Matrix.add_apply, lifted_low, SimpleGraph.adjMatrix_apply]
  constructor
  · intro i j
    have h := binary i j
    rw [entry] at h
    split at h <;> rcases h with h|h <;> first | left; linarith | right; left; linarith | right; right; linarith
  intro i
  have h := binary i i
  rw [entry] at h
  simp at h
  rcases h with h|h <;> linarith

theorem correction_row (hk : CorrectionSpec G q K) (i : ↥(L G q)) :
    ∑ j, K i j = (delta G q i:ℝ) := by
  simpa [mulVec,dotProduct] using congrFun hk.1.2.2 i

theorem correction_total (cap : ∀ i, G.degree i ≤ q+1) (hk : CorrectionSpec G q K) :
    ∑ i, ∑ j, K i j = (W G q:ℝ) := by
  simp_rw [correction_row G q K hk]
  have e : (∑ i : ↥(L G q), delta G q i) = W G q := by
    rw [← sum_low_delta G q cap]
    exact (sum_attach (L G q) (delta G q)).trans rfl
  exact_mod_cast e

theorem plane_bound (hf : Sparse G 2) (hn : n = q^2+q+1) (odd : q%2=1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    {b : ℕ} (small : 33554432*(1+2*b) ≤ q)
    (many : (10000000000000000000 + 2*b)*q ≤ (C G q).card)
    (he : 2*G.edgeFinset.card + 2*b = q*(q+1)^2) :
    ∀ i, q ≤ G.degree i + b := by
  have base : 10000000000000000000*q ≤ (C G q).card :=
    (Nat.mul_le_mul_right q (Nat.le_add_right _ _)).trans many
  have eq := plane_W G q hn he
  have hw : 33554432 * W G q ≤ 33554433 * (q : ℤ) := by omega
  have hx := no_X G q hf hn cap hq hw base
  have inj := graph_injective G q hf hn cap hq hw base
  obtain ⟨A,hA,_⟩ := graph_integer_correction G q hf hn cap hq hw base
  have hk : CorrectionSpec G q A := hA
  have tr : (q:ℝ)+1 ≤ ∑ i, A i i :=
    completed_trace_bound G q A hf hn cap hx inj hk (by omega) odd
  obtain ⟨entries,diag⟩ := correction_entries G q A (completed_binary G q A hf cap hx inj hk)
  have total : (∑ i, ∑ j, A i j) = (q:ℝ)+1+2*b := by
    rw [correction_total G q A cap hk,eq]
    push_cast
    rfl
  have budget := Signs.budget A q b entries diag tr total
  have nn := graph_nonnegative G q A hf hn cap hq hw many hk budget
  intro i
  by_cases hi : i ∈ L G q
  · let j : ↥(L G q) := ⟨i,hi⟩
    have r := Signs.row_bound A q b hk.1.2.1 entries nn tr total j
    rw [correction_row G q A hk] at r
    have hz : delta G q i ≤ (b:ℤ)+1 := by exact_mod_cast r
    unfold delta at hz
    omega
  have := (mem_lowSet G q).not.mp hi
  omega

theorem stability : Stability := by
  intro B
  refine ⟨10000000000000000000+2*B, 1000000000000000000000 + 33554432*(1+2*B), ?_⟩
  intro q hq odd F b hf cap rows hb he
  refine plane_bound F q hf rfl odd cap (by omega) (by omega) ?_ he
  exact (Nat.mul_le_mul_right q (show 10000000000000000000 + 2*b ≤
    10000000000000000000 + 2*B by omega)).trans rows

theorem upper_of_extraction (furedi : ∃ Q : ℕ, ∀ q ≥ Q, PlaneBound q)
    (extract : Extraction) :
    ∃ Q : ℕ, ∀ q ≥ Q, q%2 = 1 → Target q :=
  eventual_upper_of_inputs furedi extract stability

#print axioms correction_entries
#print axioms correction_total
#print axioms plane_bound
#print axioms stability
#print axioms upper_of_extraction
end

end Erdos614.Odd.Plane
