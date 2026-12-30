module

public import OddCap

/-!
# Complete rows and the degree profile

Exact identity and parity lower bound from equation (4).
-/
@[expose] public section
namespace Erdos614.Odd
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def profileS : ℤ := ∑ i ∈ lowSet G q, (delta G q i - 1)
def profileR : ℤ := ∑ i ∈ lowSet G q, delta G q i * (delta G q i - 1)
def profileDL : ℤ := ∑ i ∈ lowSet G q, ∑ j ∈ G.neighborFinset i, delta G q j
def profileE : ℤ := ∑ i ∈ (lowSet G q)ᶜ, max (u G i - 1) 0

@[simp] theorem mem_lowSet {i : Fin n} : i ∈ lowSet G q ↔ G.degree i ≤ q := by
  simp [lowSet]

theorem low_delta {i : Fin n} (hi : i ∈ lowSet G q) : 1 ≤ delta G q i := by
  have := (mem_lowSet G q).mp hi
  unfold delta
  omega

theorem outside_low (cap : ∀ i, G.degree i ≤ q+1)
    {i : Fin n} (hi : i ∈ (lowSet G q)ᶜ) : G.degree i = q+1 := by
  simp only [mem_compl, mem_lowSet] at hi
  have := cap i
  omega

theorem sum_low_delta (cap : ∀ i, G.degree i ≤ q+1) :
    (∑ i ∈ lowSet G q, delta G q i) = W G q := by
  rw [← sum_delta G q]
  apply sum_subset (subset_univ _)
  intro i _ hi
  unfold delta
  rw [outside_low G q cap (mem_compl.mpr hi)]
  push_cast
  ring

theorem profileS_eq (cap : ∀ i, G.degree i ≤ q+1) :
    profileS G q = W G q - (lowSet G q).card := by
  rw [profileS,sum_sub_distrib,sum_low_delta G q cap,sum_const,nsmul_eq_mul,mul_one]

theorem profile_identity (hf : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) :
    ((completeRows G q).card : ℤ) =
      ((q:ℤ)+2)*(2*q-W G q)-2*q + 2*profileS G q + profileR G q +
        profileDL G q + profileE G q := by
  have hn' : n = q*q+q := by simpa [pow_two] using hn
  have lo (i : Fin n) : u G i + delta G q i ^ 2 =
      ((q:ℤ)+1)*delta G q i - 1 + delta G q i*(delta G q i-1) +
        ∑ j ∈ G.neighborFinset i, delta G q j := by
    rw [row G q hf hn' i]
    ring
  have hi (i : Fin n) (h : i ∈ (lowSet G q)ᶜ) : u G i + delta G q i ^ 2 =
      1 - (if i ∈ completeRows G q then (1:ℤ) else 0) + max (u G i-1) 0 := by
    have hd := outside_low G q cap h
    have hz : delta G q i = 0 := by unfold delta; omega
    have hu := u_nonneg G i
    simp only [hz,mem_completeRows_iff,hd,true_and]
    split <;> omega
  have hc : (∑ i ∈ (lowSet G q)ᶜ, if i ∈ completeRows G q then (1:ℤ) else 0) =
      (completeRows G q).card := by
    have hsub : completeRows G q ⊆ (lowSet G q)ᶜ := by
      intro i h
      simp [(mem_completeRows_iff.mp h).1]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    simp
  have e := variance G q hf hn'
  rw [← sum_add_sum_compl (lowSet G q), sum_congr rfl (fun i _ => lo i),
    sum_congr (s₁ := (lowSet G q)ᶜ) rfl hi] at e
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one,
    hc,sum_low_delta G q cap] at e
  have hcard : ((lowSet G q).card : ℤ) + ((lowSet G q)ᶜ.card : ℤ) = n := by
    exact_mod_cast (by simp :
      (lowSet G q).card + (lowSet G q)ᶜ.card = n)
  have hnz : (n : ℤ) = (q : ℤ)^2 + q := by exact_mod_cast hn
  rw [profileS_eq G q cap,profileR,profileDL,profileE]
  linarith only [e,hcard,hnz]

theorem U_symm (i j : Fin n) : U G i j = U G j i := by
  by_cases h : i = j
  · subst j; rfl
  simp only [U,Matrix.of_apply,Witness.miss,Witness.slot,ite_eq_right h,ite_eq_right (Ne.symm h),
    Witness.paths]
  have he : G.commonNeighbors i j = G.commonNeighbors j i := G.commonNeighbors_symm i j
  exact congrArg (fun t : ℕ => ((1 - t : ℕ) : ℤ))
    (Fintype.card_congr (Equiv.cast (congrArg (fun s : Set (Fin n) => ↥s) he)))

theorem exposed_profile (hf : Sparse G 2) (ho : q%2 = 1)
    (cap : ∀ i, G.degree i ≤ q+1) :
    W G q - 2*profileS G q ≤ profileDL G q + 2*profileE G q := by
  let t (i : Fin n) := ∑ j ∈ G.neighborFinset i, if j ∈ lowSet G q then U G i j else 0
  have te : (∑ i, t i) = ∑ i ∈ lowSet G q, exposed G i := by
    change (∑ i, ∑ j ∈ G.neighborFinset i, if j ∈ lowSet G q then U G i j else 0) = _
    simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    conv_rhs => rw [show lowSet G q = univ.filter fun i => i ∈ lowSet G q by ext; simp]
    simp_rw [sum_filter, exposed, SimpleGraph.neighborFinset_eq_filter, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ lowSet G q
    · simp only [ite_eq_left h]
      exact sum_congr rfl fun j _ => by rw [G.adj_comm, U_symm G j i]
    · simp [h]
  have lb : W G q - 2*profileS G q ≤ ∑ i ∈ lowSet G q, exposed G i := by
    rw [← sum_low_delta G q cap,profileS,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have hd := (mem_lowSet G q).mp hi
    have hpt := exposed_parity G hf i
    have ht : 0 ≤ exposed G i := sum_nonneg fun _ _ => U_nonneg G _ _
    unfold delta
    omega
  rw [← te, ← sum_add_sum_compl (lowSet G q)] at lb
  apply lb.trans
  apply add_le_add
  · unfold profileDL
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · rename_i hj
      have hd := low_delta G q hj
      simp only [U,Matrix.of_apply,Witness.miss]
      omega
    · exact delta_nonneg cap j
  · rw [profileE,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hd := outside_low G q cap hi
    have hpt := exposed_parity G hf i
    have ht : t i ≤ exposed G i := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      · exact U_nonneg G _ _
    have hu : exposed G i ≤ u G i := sum_le_univ_sum_of_nonneg fun _ => U_nonneg G _ _
    omega

/-- Equivalent form of the internal incidence cost used in the draft. -/
theorem profileDL_weight (cap : ∀ i, G.degree i ≤ q+1) :
    profileDL G q = ∑ i ∈ lowSet G q,
      delta G q i * ((G.neighborFinset i ∩ lowSet G q).card : ℤ) := by
  unfold profileDL
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ i, delta G q i * ((G.neighborFinset i ∩ lowSet G q).card : ℤ) := by
      apply sum_congr rfl
      intro i _
      have he : G.neighborFinset i ∩ lowSet G q =
          (lowSet G q).filter fun j => G.Adj j i := by
        ext j
        simp [G.adj_comm i j,and_comm]
      rw [he, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    _ = _ := by
      simp_rw [← SimpleGraph.neighborFinset_eq_filter]
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h := outside_low G q cap (mem_compl.mpr hi)
      have hz : delta G q i = 0 := by unfold delta; omega
      simp [hz]

theorem profile_costs (cap : ∀ i, G.degree i ≤ q+1) :
    0 ≤ profileS G q ∧ 2*profileS G q ≤ profileR G q ∧
    0 ≤ profileDL G q ∧ 0 ≤ profileE G q := by
  refine ⟨sum_nonneg (fun _ h => sub_nonneg.mpr (low_delta G q h)),?_,
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => delta_nonneg cap _,
    sum_nonneg fun _ _ => le_max_right _ _⟩
  rw [profileS,mul_sum,profileR]
  refine sum_le_sum fun i hi => ?_
  have h := low_delta G q hi
  rcases h.eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

/-- The two estimates of equation (4), in a form retaining the cost terms. -/
theorem profile_bounds (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1)
    (cap : ∀ i, G.degree i ≤ q+1)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    (q:ℤ)+3+3*profileS G q ≤ (completeRows G q).card ∧
    2*profileS G q + profileR G q + profileDL G q + profileE G q + 4 ≤
      (completeRows G q).card := by
  have h := profile_identity G q hf hn cap
  have hp := exposed_profile G q hf ho cap
  obtain ⟨_,hw,_⟩ := signed_budget G q hf hn he
  obtain ⟨_,hr,hd,_⟩ := profile_costs G q cap
  constructor
  · linarith only [h,hp,hr,hd,mul_le_mul_of_nonneg_left hw
      (show (0:ℤ) ≤ 2*(q:ℤ)+3 by positivity)]
  · linarith only [h,mul_le_mul_of_nonneg_left hw
      (show (0:ℤ) ≤ (q:ℤ)+2 by positivity)]

theorem profile_lower (hf : Sparse G 2) (hn : n = q^2+q) (ho : q%2 = 1)
    (hq : 65536 ≤ q) (he : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    (q:ℤ)+3+3*profileS G q ≤ (completeRows G q).card :=
  (profile_bounds G q hf hn ho (odd_degree_cap G q hf hn ho hq he) he).1

/-- The high vertices not in X of the draft. -/
def exceptionalHigh := (lowSet G q)ᶜ.filter fun i => u G i ≠ 1

theorem exceptional_budget (cap : ∀ i, G.degree i ≤ q+1) :
    ((exceptionalHigh G q).card : ℤ) ≤ (completeRows G q).card + profileE G q ∧
    (∑ i ∈ exceptionalHigh G q, u G i) ≤ 2 * profileE G q := by
  have cc : (∑ i ∈ (lowSet G q)ᶜ, if i ∈ completeRows G q then (1:ℤ) else 0) =
      (completeRows G q).card := by
    have hsub : completeRows G q ⊆ (lowSet G q)ᶜ := by
      intro i h
      simp [(mem_completeRows_iff.mp h).1]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    simp
  unfold exceptionalHigh profileE
  constructor
  · rw [← sum_boole, ← cc, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hu := u_nonneg G i
    simp only [mem_completeRows_iff,outside_low G q cap hi,true_and]
    split <;> split <;> omega
  · rw [sum_filter,mul_sum]
    refine sum_le_sum fun i _ => ?_
    split <;> omega

theorem profile_square (cap : ∀ i, G.degree i ≤ q+1) (i : Fin n) :
    delta G q i ^ 2 ≤ 2 * profileR G q + 1 := by
  have nn (j : Fin n) (_ : j ∈ lowSet G q) : 0 ≤ delta G q j * (delta G q j - 1) := by
    exact mul_nonneg (delta_nonneg cap j) (sub_nonneg.mpr (low_delta G q ‹_›))
  by_cases hi : i ∈ lowSet G q
  · have h : delta G q i * (delta G q i - 1) ≤ profileR G q :=
      single_le_sum (f := fun j => delta G q j * (delta G q j - 1)) nn hi
    linarith only [h,sq_nonneg (delta G q i - 1)]
  · have h := outside_low G q cap (mem_compl.mpr hi)
    have hr : 0 ≤ profileR G q := sum_nonneg nn
    have hz : delta G q i = 0 := by unfold delta; omega
    rw [hz]
    omega

#print axioms profile_identity
#print axioms exposed_profile
#print axioms profileDL_weight
#print axioms profile_costs
#print axioms profile_bounds
#print axioms profile_lower
#print axioms exceptional_budget
#print axioms profile_square
end
end Erdos614.Odd
