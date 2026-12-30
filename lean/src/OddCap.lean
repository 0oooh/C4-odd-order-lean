module

public import OddIdentity
public import OddVariance
public import OddPacking

/-!
# Excluding excessive degrees at one vertex below the plane order
-/
@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def lowSet := univ.filter fun i => G.degree i ≤ q
def shortage (i : Fin n) := q + 1 - G.degree i
def excess (i : Fin n) := G.degree i - (q+1)
def exposed (i : Fin n) : ℤ := ∑ j ∈ G.neighborFinset i, U G i j

theorem delta_split (i : Fin n) :
    delta G q i = (shortage G q i : ℤ) - excess G q i := by
  unfold delta shortage excess
  omega

theorem signed_budget (hf : Sparse G 2) (hn : n = q^2+q)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    0 ≤ W G q ∧ W G q ≤ 2*(q : ℤ)-2 ∧
    (∑ i, shortage G q i ^ 2) + (∑ i, excess G q i ^ 2) ≤ 4*q^2 := by
  have eq := variance G q hf (by simpa [pow_two] using hn)
  have hu : 0 ≤ ∑ i, u G i := sum_nonneg fun i _ => u_nonneg G i
  rw [sum_add_distrib] at eq
  have hsq : 0 ≤ ∑ i, delta G q i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have en : (n : ℤ) = (q : ℤ)^2 + q := by exact_mod_cast hn
  have low : 0 ≤ W G q := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (show 0 < 2*(q : ℤ)+1 by positivity) h,
      show (0 : ℤ) ≤ n by positivity]
  have high : W G q ≤ 2*(q : ℤ)-2 := by
    have h : (q : ℤ)*((q : ℤ)+1)^2 < 2*G.edgeFinset.card + 2*(q : ℤ) := by
      exact_mod_cast he
    have hd : (q : ℤ)*((q : ℤ)+1)^2 = 2*((q : ℤ)*((q : ℤ)+1)^2/2) := by
      have e : (q : ℤ)*((q : ℤ)+1)^2 = (q : ℤ)*((q : ℤ)+1)*((q : ℤ)+1) := by ring
      rw [e]
      rcases Int.even_or_odd (q : ℤ) with ⟨k,hk⟩ | ⟨k,hk⟩
      · have z : (q : ℤ)*((q : ℤ)+1)*((q : ℤ)+1) = 2*(k*(q+1:ℤ)*(q+1:ℤ)) := by
          rw [hk]; ring
        rw [z]; omega
      · have z : (q : ℤ)*((q : ℤ)+1)*((q : ℤ)+1) = 2*((q : ℤ)*(k+1)*(q+1:ℤ)) := by
          rw [hk]; ring
        rw [z]; omega
    unfold W
    rw [en, show ((q : ℤ)^2+q)*(q+1) = (q : ℤ)*((q : ℤ)+1)^2 by ring]
    omega
  refine ⟨low,high,?_⟩
  have s (i : Fin n) : delta G q i ^ 2 =
      (shortage G q i : ℤ)^2 + (excess G q i : ℤ)^2 := by
    rw [delta_split]
    unfold shortage excess
    rcases le_total (G.degree i) (q+1) with h|h
    · simp [Nat.sub_eq_zero_of_le h]
    · simp [Nat.sub_eq_zero_of_le h]
  simp_rw [s] at eq
  rw [sum_add_distrib] at eq
  zify
  linarith only [eq, hu, en,
    mul_le_mul_of_nonneg_left high (show (0:ℤ) ≤ 2*(q:ℤ)+1 by positivity), sq_nonneg (q:ℤ),
    Int.natCast_nonneg q]

set_option maxHeartbeats 900000 in
theorem cap_from_parity (hf : Sparse G 2) (hn : n = q^2+q) (hq : 65536 ≤ q)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q)
    (hpar : 2*q + 2*(∑ i, excess G q i * ((G.neighborFinset i) \ lowSet G q).card) ≤
      2*(completeRows G q).card + 5*(∑ i, excess G q i)) :
    ∀ i, G.degree i ≤ q+1 := by
  obtain ⟨hw0,hw,hs⟩ := signed_budget G q hf hn he
  have sw := sum_delta G q
  simp_rw [delta_split] at sw
  rw [sum_sub_distrib] at sw
  refine degree_cap G (q := q) (a := shortage G q) (b := excess G q) (L := lowSet G q)
    (C := (completeRows G q).card) (by simpa using hn) hq ?_ ?_ ?_ ?_ ?_ ?_ hs ?_ ?_ ?_
  · exact fun i j h => codegree_bound G (by decide) hf h
  · intro i
    unfold shortage excess
    omega
  · intro i
    unfold shortage excess
    exact Nat.mul_eq_zero.mpr (by omega)
  · intro i
    simp [lowSet,shortage]
  · zify
    omega
  · zify
    omega
  · intro i
    rcases Nat.eq_zero_or_pos (excess G q i) with h|h
    · simp [h]
    have z : shortage G q i = 0 := by unfold shortage; unfold excess at h; omega
    have r := row G q hf (by simpa [pow_two] using hn) i
    simp_rw [delta_split] at r
    rw [sum_sub_distrib,z,Nat.cast_zero,zero_sub,mul_neg] at r
    zify
    have h0 : 0 ≤ ∑ j ∈ G.neighborFinset i, (excess G q j : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    have := u_nonneg G i
    omega
  · intro i hi
    apply card_le_card
    intro j hj
    obtain ⟨hd,hu⟩ := mem_completeRows_iff.mp hj
    have had : G.Adj j i := zero_row_adj G q hf hu (by unfold delta; unfold excess at hi; omega)
    simp [lowSet,had.symm,hd]
  · convert hpar using 1
    have hdec : (fun a b : Fin n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
    rw [hdec]

theorem exposed_parity (hf : Sparse G 2) (i : Fin n) :
    exposed G i % 2 = (G.degree i : ℤ) % 2 := by
  let S := G.neighborFinset i
  let f (j k : Fin n) : ℤ := if j < k ∧ G.Adj j k then 1 else 0
  have h (j : Fin n) (hj : j ∈ S) :
      U G i j + (∑ k ∈ S, f j k) + (∑ k ∈ S, f k j) = 1 := by
    have ne := ((G.mem_neighborFinset i j).mp hj).ne
    have eq : (∑ k ∈ S, f j k) + (∑ k ∈ S, f k j) = (Witness.paths G i j : ℤ) := by
      rw [← sum_add_distrib]
      have he : Witness.paths G i j = (S.filter fun k => G.Adj j k).card := by
        rw [Witness.paths, ← Set.toFinset_card]
        congr 1
        ext
        simp [SimpleGraph.mem_commonNeighbors,S]
      rw [he, ← sum_boole]
      refine sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · simp [f,hjk,hjk.not_gt]
      · subst k; simp [f]
      · simp [f,hjk,hjk.not_gt,G.adj_comm k j]
    rw [add_assoc, eq]
    have hb := Witness.bound hf i j
    simp only [U,Matrix.of_apply,Witness.miss,Witness.slot,ite_eq_right ne] at hb ⊢
    omega
  have hc := sum_congr (s₁ := S) rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_comm (s := S) (t := S) (f := fun j k => f k j)] at hc
  unfold S at hc
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
  unfold exposed
  omega

private theorem flip (f : Fin n → Fin n → ℤ) :
    (∑ i, ∑ j ∈ G.neighborFinset i, f i j) =
      ∑ i, ∑ j ∈ G.neighborFinset i, f j i := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [G.adj_comm]

private theorem umirror (i j : Fin n) : U G i j = U G j i := by
  by_cases h : i = j
  · subst j; rfl
  simp only [U,Matrix.of_apply,Witness.miss,Witness.slot,ite_eq_right h,ite_eq_right (Ne.symm h),
    Witness.paths]
  have he : G.commonNeighbors i j = G.commonNeighbors j i := G.commonNeighbors_symm i j
  exact congrArg (fun t : ℕ => ((1 - t : ℕ) : ℤ)) (Fintype.card_congr (Equiv.cast (congrArg (fun s : Set (Fin n) => ↥s) he)))

private def fromLow (i : Fin n) : ℤ :=
  ∑ j ∈ G.neighborFinset i, if j ∈ lowSet G q then U G j i else 0

private def outside (i : Fin n) : ℤ :=
  ∑ j ∈ G.neighborFinset i, if i ∈ lowSet G q then 0 else (excess G q j : ℤ)

private theorem low_balance :
    (∑ i, fromLow G q i) = ∑ i, if i ∈ lowSet G q then exposed G i else 0 := by
  unfold fromLow
  rw [flip G (fun i j => if j ∈ lowSet G q then U G j i else 0)]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ lowSet G q <;> simp [h,exposed]

private theorem outside_balance :
    (∑ i, outside G q i) =
      ∑ i, (excess G q i : ℤ) * ((G.neighborFinset i) \ lowSet G q).card := by
  unfold outside
  rw [flip G (fun i j => if i ∈ lowSet G q then 0 else (excess G q j : ℤ))]
  refine sum_congr rfl fun i _ => ?_
  rw [show (G.neighborFinset i) \ lowSet G q =
    (G.neighborFinset i).filter (fun j => j ∉ lowSet G q) by ext; simp]
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  simp

set_option maxHeartbeats 600000 in
private theorem parity_row (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1) (i : Fin n) :
    4 - 3*(shortage G q i : ℤ) - 2*excess G q i -
      2*(if i ∈ completeRows G q then 1 else 0 : ℤ) + 2*(q:ℤ)*excess G q i +
      2*outside G q i + fromLow G q i ≤
    2*(∑ j ∈ G.neighborFinset i, (shortage G q j : ℤ)) +
      (if i ∈ lowSet G q then exposed G i else 0) := by
  have hflu : fromLow G q i ≤ exposed G i := by
    apply sum_le_sum
    intro j _
    rw [umirror G j i]
    split
    · exact le_rfl
    · exact U_nonneg G _ _
  have het : exposed G i ≤ u G i := sum_le_univ_sum_of_nonneg fun _ => U_nonneg G _ _
  have hpt := exposed_parity G hf i
  have ht : 0 ≤ exposed G i := sum_nonneg fun _ _ => U_nonneg G _ _
  have hl : i ∈ lowSet G q ↔ G.degree i ≤ q := by simp [lowSet]
  by_cases h : i ∈ lowSet G q
  · have hfl : fromLow G q i ≤ ∑ j ∈ G.neighborFinset i, (shortage G q j : ℤ) := by
      apply sum_le_sum
      intro j _
      split
      · rename_i hj
        have hj' : G.degree j ≤ q := by simpa [lowSet] using hj
        simp only [U,Matrix.of_apply,Witness.miss,shortage]
        omega
      · exact Int.natCast_nonneg _
    have hls := hl.mp h
    have h0 : excess G q i = 0 := by unfold excess; omega
    have hz : outside G q i = 0 := by simp [outside,h]
    rw [ite_eq_left h,hz,h0,Nat.cast_zero,mul_zero,mul_zero]
    have hnn : 0 ≤ ∑ j ∈ G.neighborFinset i, (shortage G q j : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold shortage at *
    split <;> omega
  · have hls := mt hl.mpr h
    have h0 : shortage G q i = 0 := by unfold shortage; omega
    have r := row G q hf (by simpa [pow_two] using hn) i
    simp_rw [delta_split] at r
    rw [sum_sub_distrib,h0,Nat.cast_zero,zero_sub,mul_neg] at r
    have hz : outside G q i = ∑ j ∈ G.neighborFinset i, (excess G q j : ℤ) := by
      simp [outside,h]
    simp only [ite_eq_right h,hz,h0,Nat.cast_zero,mem_completeRows_iff]
    have haux : 2 + fromLow G q i ≤ 2*u G i + 2*excess G q i +
        2*(if G.degree i = q+1 ∧ u G i = 0 then 1 else 0 : ℤ) := by
      unfold excess
      split <;> omega
    linarith only [r,haux]

set_option maxHeartbeats 600000 in
/-- In the sum of the local inequalities the low endpoints of triangle-free
edges cancel. Retaining the weighted incidences outside the low set gives
the required form of the parity estimate, with six units of slack. -/
theorem parity_cap_bound (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    2*q + 6 + 2*(∑ i, excess G q i * ((G.neighborFinset i) \ lowSet G q).card) ≤
      2*(completeRows G q).card + 5*(∑ i, excess G q i) := by
  have h := sum_le_sum (s := univ) (fun i _ => parity_row G q hf hn ho i)
  have hcomp : (∑ i, if i ∈ completeRows G q then (1:ℤ) else 0) =
      ((completeRows G q).card : ℤ) := by simp
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, hcomp, low_balance, outside_balance, sum_neighbors] at h
  have hd : (∑ j, (G.degree j : ℤ)*(shortage G q j : ℤ)) ≤
      (q:ℤ)*(∑ i, (shortage G q i : ℤ)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt (G.degree i) q with h|h
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg _)
    · simp [shortage,Nat.sub_eq_zero_of_le h]
  have sw := sum_delta G q
  simp_rw [delta_split] at sw
  rw [sum_sub_distrib] at sw
  have en : (n : ℤ) = (q : ℤ)^2 + q := by exact_mod_cast hn
  have hw := (signed_budget G q hf hn he).2.1
  zify
  linarith only [h, hd, en, mul_le_mul_of_nonneg_left (sw.le.trans hw)
    (show (0:ℤ) ≤ 2*(q:ℤ)+3 by positivity)]

/-- Counterexamples at odd parameters above the numerical threshold have
maximum degree at most q+1. -/
theorem odd_degree_cap (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1)
    (hq : 65536 ≤ q) (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    ∀ i, G.degree i ≤ q+1 := by
  apply cap_from_parity G q hf hn hq he
  have := parity_cap_bound G q hf hn ho he
  omega

theorem initial_complete_rows (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1)
    (hq : 65536 ≤ q) (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    q+3 ≤ (completeRows G q).card := by
  have ht := parity_cap_bound G q hf hn ho he
  have hz (i : Fin n) : excess G q i = 0 :=
    Nat.sub_eq_zero_of_le (odd_degree_cap G q hf hn ho hq he i)
  simp only [hz, sum_const_zero, zero_mul] at ht
  omega

#print axioms initial_complete_rows
#print axioms signed_budget
#print axioms cap_from_parity
#print axioms exposed_parity
#print axioms parity_cap_bound
#print axioms odd_degree_cap
end
end Erdos614.Odd
