module

public import OddObstruction
public import OddAbsolute

/-!
# Completion at plane order

Extend the integral low-by-low correction by zero. Regularity makes
the residual commute with the corrected matrix, and the rank of the
incidence block forces that residual to vanish. The entries are then
binary, so the corrected rows form an incidence system.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
variable (K : Matrix ↥(L G q) ↥(L G q) ℝ)

/-- The predicate on the output of integer_correction. -/
def CorrectionSpec : Prop :=
  (incidenceBlock G q * K = (missingBlock G q).map Int.cast ∧ Kᵀ = K ∧
    K *ᵥ (fun _ => 1) = fun i : ↥(L G q) => (delta G q i : ℝ)) ∧
    ∀ i j, ∃ z : ℤ, K i j = (z : ℝ)

def liftedCorrection : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if hi : i ∈ L G q then
    if hj : j ∈ L G q then K ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def completed : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ + liftedCorrection G q K

theorem lifted_low (i j : ↥(L G q)) :
    liftedCorrection G q K i j = K i j := by
  simp only [liftedCorrection,of_apply,dite_eq_left i.prop,dite_eq_left j.prop]

theorem lifted_row {i : Fin n} (hi : i ∉ L G q) (j : Fin n) :
    liftedCorrection G q K i j = 0 := by
  simp only [liftedCorrection,of_apply,dite_eq_right hi]

theorem lifted_col (i : Fin n) {j : Fin n} (hj : j ∉ L G q) :
    liftedCorrection G q K i j = 0 := by
  simp only [liftedCorrection,of_apply,dite_eq_right hj,dite_eq_ite,ite_self]

private theorem not_low_R (r : ↥(R G q)) : r.val ∉ L G q := by
  have hd := (mem_H G q).mp ((mem_R G q).mp r.prop).1
  simp [L,hd]

theorem completed_on_R (r : ↥(R G q)) (j : Fin n) :
    completed G q K r j = G.adjMatrix ℝ r j := by
  rw [completed,Matrix.add_apply,lifted_row G q K (not_low_R G q r),add_zero]

theorem completed_symm (hk : CorrectionSpec G q K) (i j : Fin n) :
    completed G q K i j = completed G q K j i := by
  have adj : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := by
    simp only [SimpleGraph.adjMatrix_apply,G.adj_comm i j]
  rw [completed,Matrix.add_apply,Matrix.add_apply,adj]
  congr 1
  by_cases hi : i ∈ L G q
  · by_cases hj : j ∈ L G q
    · rw [lifted_low G q K ⟨i,hi⟩ ⟨j,hj⟩,lifted_low G q K ⟨j,hj⟩ ⟨i,hi⟩]
      exact congrArg (fun A : Matrix ↥(L G q) ↥(L G q) ℝ => A ⟨j,hj⟩ ⟨i,hi⟩) hk.1.2.1
    rw [lifted_col G q K _ hj,lifted_row G q K hj]
  rw [lifted_row G q K hi,lifted_col G q K _ hi]

theorem completed_integral (hk : CorrectionSpec G q K) (i j : Fin n) :
    ∃ z : ℤ, completed G q K i j = (z : ℝ) := by
  have lift : ∃ z : ℤ, liftedCorrection G q K i j = (z : ℝ) := by
    by_cases hi : i ∈ L G q
    · by_cases hj : j ∈ L G q
      · rw [lifted_low G q K ⟨i,hi⟩ ⟨j,hj⟩]
        exact hk.2 _ _
      exact ⟨0, by rw [lifted_col G q K _ hj,Int.cast_zero]⟩
    exact ⟨0, by rw [lifted_row G q K hi,Int.cast_zero]⟩
  obtain ⟨z,hz⟩ := lift
  exact ⟨G.adjMatrix ℤ i j + z, by
    simp only [completed,Matrix.add_apply,hz,SimpleGraph.adjMatrix_apply,
      Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero]⟩

theorem lifted_sum (cap : ∀ i, G.degree i ≤ q+1) (hk : CorrectionSpec G q K)
    (i : Fin n) : (∑ j, liftedCorrection G q K i j) = (delta G q i : ℝ) := by
  by_cases hi : i ∈ L G q
  · have e : (∑ j : ↥(L G q), liftedCorrection G q K i j) =
        ∑ j, liftedCorrection G q K i j :=
      (sum_attach (L G q) (liftedCorrection G q K i)).trans
        (sum_subset (subset_univ _) fun j _ hj => lifted_col G q K i hj)
    rw [← e]
    have h := congrFun hk.1.2.2 ⟨i,hi⟩
    simpa only [mulVec,dotProduct,mul_one,lifted_low G q K ⟨i,hi⟩] using h
  have hd := outside_low G q cap (mem_compl.mpr hi)
  simp [lifted_row G q K hi,delta,hd]

theorem completed_sum (cap : ∀ i, G.degree i ≤ q+1) (hk : CorrectionSpec G q K)
    (i : Fin n) : (∑ j, completed G q K i j) = (q : ℝ)+1 := by
  have adj : (∑ j, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
    simp [SimpleGraph.adjMatrix_apply,← SimpleGraph.neighborFinset_eq_filter]
  simp only [completed, Matrix.add_apply, sum_add_distrib, adj, lifted_sum G q K cap hk, delta]
  push_cast
  ring

private theorem adj_high_square (hf : Sparse G 2) (r : ↥(R G q)) (j : Fin n) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) r j =
      ((q : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) r j + 1 - (U G r j : ℝ) := by
  have hd := (mem_H G q).mp ((mem_R G q).mp r.prop).1
  have hz : delta G q r = 0 := by unfold delta; omega
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A r j) (adjacency G q hf)
  simp only [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.diagonal_apply, hz, ite_self, sub_zero] at h ⊢
  exact_mod_cast h

theorem adj_lifted (cap : ∀ i, G.degree i ≤ q+1) (hk : CorrectionSpec G q K)
    (r : ↥(R G q)) (j : Fin n) :
    (G.adjMatrix ℝ * liftedCorrection G q K) r j = (U G r j : ℝ) := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  by_cases hj : j ∈ L G q
  · rw [← incidence_full G q r (fun i => liftedCorrection G q K i j)
      (fun _ hi => lifted_row G q K hi j)]
    have h := congrArg (fun A : Matrix ↥(R G q) ↥(L G q) ℝ => A r ⟨j,hj⟩) hk.1.1
    simpa only [mulVec,dotProduct,Matrix.mul_apply,Matrix.map_apply,missingBlock,of_apply,
      fun i => lifted_low G q K i ⟨j,hj⟩] using h
  have high := (mem_H G q).mpr (outside_low G q cap (mem_compl.mpr hj))
  rw [((mem_R G q).mp r.prop).2 j high]
  simp [fun i => lifted_col G q K i hj]

private theorem completed_mul_R (r : ↥(R G q)) (E : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (completed G q K * E) r j = (G.adjMatrix ℝ * E) r j := by
  simp only [Matrix.mul_apply,completed_on_R]

theorem completed_high_square (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hk : CorrectionSpec G q K) (r : ↥(R G q)) (j : Fin n) :
    (completed G q K * completed G q K) r j =
      ((q : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) r j + 1 := by
  rw [completed_mul_R, completed, Matrix.mul_add, Matrix.add_apply, adj_high_square G q hf,
    adj_lifted G q K cap hk, sub_add_cancel]

/-- A residual supported in the low rows must vanish if it commutes with M. -/
private theorem residual_zero (cap : ∀ i, G.degree i ≤ q+1) (hx : X G q = ∅)
    (inj : Function.Injective (incidenceBlock G q).mulVec)
    (E : Matrix (Fin n) (Fin n) ℝ)
    (comm : completed G q K * E = E * completed G q K)
    (zeroR : ∀ r : ↥(R G q), ∀ j, E r j = 0) : E = 0 := by
  have outside (i : Fin n) (hi : i ∉ L G q) : i ∈ R G q := by
    have full := (mem_H G q).mpr (outside_low G q cap (mem_compl.mpr hi))
    by_contra h
    have inX : i ∈ X G q := mem_sdiff.mpr ⟨full,h⟩
    rw [hx] at inX
    exact notMem_empty _ inX
  ext i j
  have outsideE (k : Fin n) (hk : k ∉ L G q) : E k j = 0 :=
    zeroR ⟨k,outside k hk⟩ j
  by_cases hi : i ∈ L G q
  · have v : incidenceBlock G q *ᵥ (fun k => E k j) = 0 := by
      funext r
      calc
        _ = ∑ k ∈ G.neighborFinset r, E k j :=
          incidence_full G q r (fun k => E k j) outsideE
        _ = (completed G q K * E) r j := by
          rw [completed_mul_R,SimpleGraph.adjMatrix_mul_apply]
        _ = (E * completed G q K) r j := by rw [comm]
        _ = 0 := by simp [Matrix.mul_apply,zeroR]
    have vz : (fun k : ↥(L G q) => E k j) = 0 := inj (by rw [v,mulVec_zero])
    exact congrFun vz ⟨i,hi⟩
  exact outsideE i hi

theorem completed_square (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hx : X G q = ∅) (inj : Function.Injective (incidenceBlock G q).mulVec)
    (hk : CorrectionSpec G q K) :
    (completed G q K)^2 = (q : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      Matrix.of (fun _ _ => (1 : ℝ)) := by
  let M := completed G q K
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have mj : M * J = J * M := by
    ext i j
    simp only [Matrix.mul_apply,J,of_apply,mul_one,one_mul]
    calc
      _ = (q:ℝ)+1 := completed_sum G q K cap hk i
      _ = ∑ k, M j k := (completed_sum G q K cap hk j).symm
      _ = _ := sum_congr rfl fun k _ => completed_symm G q K hk j k
  let E := M*M - ((q:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + J)
  have comm : M * E = E * M := by
    unfold E
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc,mj]
  have zeroR (r : ↥(R G q)) (j : Fin n) : E r j = 0 := by
    unfold E M J
    rw [Matrix.sub_apply,Matrix.add_apply,of_apply,completed_high_square G q K hf cap hk,
      sub_self]
  rw [pow_two]
  exact sub_eq_zero.mp (residual_zero G q K cap hx inj E comm zeroR)

theorem completed_binary (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hx : X G q = ∅) (inj : Function.Injective (incidenceBlock G q).mulVec)
    (hk : CorrectionSpec G q K) (i j : Fin n) :
    completed G q K i j = 0 ∨ completed G q K i j = 1 := by
  choose x h using completed_integral G q K hk i
  have sq := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i)
    (completed_square G q K hf cap hx inj hk)
  simp only [pow_two,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,Matrix.of_apply,mul_one] at sq
  have eq : ∑ k, (x k : ℝ)^2 = ∑ k, (x k : ℝ) := by
    simp_rw [← h]
    rw [completed_sum G q K cap hk i,← sq]
    refine sum_congr rfl fun k _ => ?_
    rw [← completed_symm G q K hk i k,pow_two]
  have ei : ∑ k, x k ^ 2 = ∑ k, x k := by exact_mod_cast eq
  rw [h]
  exact_mod_cast row_binary x ei j

private theorem card_as_sum (S : Finset (Fin n)) :
    (S.card : ℝ) = ∑ k, if k ∈ S then (1 : ℝ) else 0 := by simp

/-- The symmetric binary completion as a set system. -/
theorem completed_rows (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hx : X G q = ∅) (inj : Function.Injective (incidenceBlock G q).mulVec)
    (hk : CorrectionSpec G q K) :
    ∃ S : Absolute.Rows n q, ∀ i j, j ∈ S.row i ↔ completed G q K i j = 1 := by
  let row (i : Fin n) := univ.filter fun j => completed G q K i j = 1
  have mem (i j) : j ∈ row i ↔ completed G q K i j = 1 := by simp [row]
  have ind (i j) : (if j ∈ row i then (1:ℝ) else 0) = completed G q K i j := by
    rcases completed_binary G q K hf cap hx inj hk i j with e|e <;> simp [mem,e]
  refine ⟨⟨row,?_,?_,?_⟩,mem⟩
  · intro i
    have h := card_as_sum (row i)
    simp only [ind,completed_sum G q K cap hk] at h
    exact_mod_cast h
  · intro i j
    rw [mem,mem,completed_symm G q K hk i j]
  · intro i j ne
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      (completed_square G q K hf cap hx inj hk)
    simp only [pow_two,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_ne ne.symm,Matrix.of_apply,mul_zero,zero_add] at h
    have ov : ((row i ∩ row j).card : ℝ) = 1 := by
      refine (card_as_sum _).trans (Eq.trans ?_ h)
      refine sum_congr rfl fun k _ => ?_
      rw [completed_symm G q K hk k j,← ind i k,← ind j k]
      by_cases a : k ∈ row i <;> by_cases b : k ∈ row j <;> simp [a,b]
    exact_mod_cast ov

/-- Absolute points are counted by the diagonal of the low block alone. -/
theorem completed_trace (S : Absolute.Rows n q)
    (hs : ∀ i j, j ∈ S.row i ↔ completed G q K i j = 1)
    (binary : ∀ i j, completed G q K i j = 0 ∨ completed G q K i j = 1) :
    K.trace = (S.loops.card : ℝ) := by
  have diag (i : Fin n) : completed G q K i i = liftedCorrection G q K i i := by
    simp [completed,SimpleGraph.adjMatrix_apply]
  calc
    K.trace = ∑ i : ↥(L G q), liftedCorrection G q K i i := by
      simp only [Matrix.trace,Matrix.diag_apply,lifted_low]
    _ = ∑ i ∈ L G q, liftedCorrection G q K i i :=
      sum_attach (L G q) (fun i => liftedCorrection G q K i i)
    _ = ∑ i, liftedCorrection G q K i i :=
      sum_subset (subset_univ _) fun i _ hi => lifted_row G q K hi i
    _ = (S.loops.card : ℝ) := by
      rw [card_as_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← diag]
      rcases binary i i with e|e <;> simp [hs,e]

theorem completed_trace_bound (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hx : X G q = ∅)
    (inj : Function.Injective (incidenceBlock G q).mulVec) (hk : CorrectionSpec G q K)
    (hq : 1 < q) (odd : q % 2 = 1) : (q:ℝ)+1 ≤ K.trace := by
  obtain ⟨S,hs⟩ := completed_rows G q K hf cap hx inj hk
  rw [completed_trace G q K S hs (completed_binary G q K hf cap hx inj hk)]
  exact_mod_cast S.plane_absolute_bound hn hq odd

#print axioms completed_sum
#print axioms completed_square
#print axioms completed_binary
#print axioms completed_rows
#print axioms completed_trace_bound

end
end Erdos614.Odd.Plane
