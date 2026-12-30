module

public import ColumnLattice

/-!
# Recovering the symmetric correction on the low vertices

The algebraic step in Section 4 of odd-order.tex. Rows may be a
proper subset of the high vertices.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset Matrix
open scoped Classical
variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ι] in
theorem incidence_injective (S : ι → Finset ρ) (B : Matrix ρ ι ℝ)
    (entries : ∀ r i, B r i = if r ∈ S i then 1 else 0)
    (overlap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    {h : ℕ} (size : ∀ i, h ≤ (S i).card) (gap : Fintype.card ι < 2*h) :
    Function.Injective B.mulVec := by
  intro x y e
  have sub : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  have rows (r : ρ) : ∑ i ∈ univ with r ∈ S i, (x-y) i = 0 := by
    have hr := congrFun sub r
    simpa only [mulVec,dotProduct,entries,sum_filter,ite_mul,one_mul,zero_mul,Pi.zero_apply] using hr
  have hz := ColumnRank.full_rank (T := univ) (S := S)
    (fun i _ j _ => overlap i j) (fun i _ => size i) (by simpa using gap) rows
  exact sub_eq_zero.mp (funext fun i => hz i (mem_univ i))

theorem left_inverse (B : Matrix ρ ι ℝ) (inj : Function.Injective B.mulVec) :
    ∃ A : Matrix ι ρ ℝ, A*B = 1 := by
  have hi : Function.Injective (Matrix.toLin' B) := inj
  obtain ⟨f,hf⟩ := (Matrix.toLin' B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' f,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact hf

theorem correction (B Y : Matrix ρ ι ℝ) (inj : Function.Injective B.mulVec)
    (comm : B*Yᵀ = Y*Bᵀ) (δ : ι → ℝ)
    (sums : Y *ᵥ (fun _ => 1) = B *ᵥ δ) :
    ∃! K : Matrix ι ι ℝ, B*K = Y ∧ Kᵀ = K ∧ K *ᵥ (fun _ => 1) = δ := by
  obtain ⟨A,inv⟩ := left_inverse B inj
  have tr : Bᵀ * Aᵀ = 1 := by rw [← transpose_mul,inv,transpose_one]
  have e : B*(A*Y)ᵀ = Y := by
    rw [transpose_mul,← Matrix.mul_assoc,comm,Matrix.mul_assoc,tr,Matrix.mul_one]
  have symm : (A*Y)ᵀ = A*Y := by
    calc
      _ = A*(B*(A*Y)ᵀ) := by rw [← Matrix.mul_assoc,inv,Matrix.one_mul]
      _ = _ := by rw [e]
  rw [symm] at e
  refine ⟨A*Y,⟨e,symm,inj ?_⟩,?_⟩
  · rw [mulVec_mulVec,e,sums]
  · intro C hc
    rw [← hc.1, ← Matrix.mul_assoc,inv,Matrix.one_mul]

#print axioms Erdos614.Odd.incidence_injective
#print axioms Erdos614.Odd.left_inverse
#print axioms Erdos614.Odd.correction

/-- A zero product with the incidence block certifies a zero residual block. -/
theorem vanish_block (B : Matrix ρ ι ℝ) (inj : Function.Injective B.mulVec)
    (E : Matrix ι ι ℝ) (he : B*E = 0) : E = 0 := by
  obtain ⟨A,inv⟩ := left_inverse B inj
  calc
    _ = A*(B*E) := by rw [← Matrix.mul_assoc,inv,Matrix.one_mul]
    _ = 0 := by rw [he,Matrix.mul_zero]

omit [DecidableEq ι] in
/-- The sum of entries equals the sum of squares in each corrected row. -/
theorem row_binary (x : ι → ℤ) (eq : ∑ i, x i ^ 2 = ∑ i, x i) :
    ∀ i, x i = 0 ∨ x i = 1 := by
  have nz (i : ι) : 0 ≤ x i ^ 2 - x i := by
    have ho : x i ≤ 0 ∨ 1 ≤ x i := by omega
    rcases ho with hi|hi
    · nlinarith
    · nlinarith
  have total : ∑ i, (x i ^ 2 - x i) = 0 := by rw [sum_sub_distrib,eq,sub_self]
  intro i
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => nz j)).mp total i (mem_univ _)
  have hz : x i * (x i-1) = 0 := by nlinarith
  simpa [sub_eq_zero] using mul_eq_zero.mp hz

#print axioms Erdos614.Odd.vanish_block
#print axioms Erdos614.Odd.row_binary

/-- A row meeting a single exceptional column recovers its entry if
the entries on every other column in the row are integral. -/
private theorem recover {I : Type*} [DecidableEq I] {x : I → ℝ}
    {r : Finset I} {i : I} (hi : i ∈ r)
    (others : ∀ k ∈ r.erase i, ∃ z : ℤ, x k = (z : ℝ))
    (total : ∃ z : ℤ, ∑ k ∈ r, x k = (z : ℝ)) :
    ∃ z : ℤ, x i = (z : ℝ) := by
  choose! w hw using others
  obtain ⟨t,ht⟩ := total
  have h : ∑ k ∈ r.erase i, x k = ∑ k ∈ r.erase i, (w k : ℝ) :=
    sum_congr rfl hw
  refine ⟨t - ∑ k ∈ r.erase i, w k,?_⟩
  rw [Int.cast_sub,Int.cast_sum,← ht,← h]
  exact eq_sub_iff_add_eq.mpr (add_sum_erase _ _ hi)

omit [Fintype ι] [Fintype ρ] [DecidableEq ρ] in
/-- Restore all exceptional rows and columns by symmetry.
T is the ordinary index set and R r records the support of row r of B. -/
theorem restore_integral (T : Finset ι) (R : ρ → Finset ι) (K : Matrix ι ι ℝ)
    (symm : Kᵀ = K)
    (test : ∀ i ∉ T, ∃ r, i ∈ R r ∧ (R r).erase i ⊆ T)
    (totals : ∀ r j, ∃ z : ℤ, ∑ i ∈ R r, K i j = (z : ℝ))
    (ordinary : ∀ i ∈ T, ∀ j ∈ T, ∃ z : ℤ, K i j = (z : ℝ)) :
    ∀ i j, ∃ z : ℤ, K i j = (z : ℝ) := by
  have first (i j : ι) (hj : j ∈ T) : ∃ z : ℤ, K i j = (z : ℝ) := by
    by_cases hi : i ∈ T
    · exact ordinary i hi j hj
    obtain ⟨r,hr,sub⟩ := test i hi
    exact recover (x := fun k => K k j) hr
      (fun k hk => ordinary k (sub hk) j hj) (totals r j)
  have second (i j : ι) (hi : i ∈ T) : ∃ z : ℤ, K i j = (z : ℝ) := by
    have e : K j i = K i j := congrArg (fun M : Matrix ι ι ℝ => M i j) symm
    rw [← e]
    exact first j i hi
  intro i j
  by_cases hi : i ∈ T
  · exact second i j hi
  obtain ⟨r,hr,sub⟩ := test i hi
  exact recover (x := fun k => K k j) hr
    (fun k hk => second k j (sub hk)) (totals r j)

#print axioms Erdos614.Odd.restore_integral

omit [Fintype ι] in
/-- From the small targets on the restricted row set to integrality of
every entry, including those in exceptional columns. Here Y consists of
the surviving rows of the integer target, restricted to ordinary columns. -/
theorem correction_integral (T : Finset ι) (R : ρ → Finset ι) (K : Matrix ι ι ℝ)
    (symm : Kᵀ = K)
    (test : ∀ i ∉ T, ∃ r, i ∈ R r ∧ (R r).erase i ⊆ T)
    (totals : ∀ r j, ∃ z : ℤ, ∑ i ∈ R r, K i j = (z : ℝ))
    (S : ι → Finset ρ) (Y : Matrix ρ ι ℤ)
    (overlap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (S i ∩ S j).card ≤ 1)
    {h : ℕ} (size : ∀ i ∈ T, h ≤ (S i).card) (gap : T.card < 2*h)
    (restricted : ∀ j ∈ T, ∀ r, ∑ i ∈ T with r ∈ S i, K i j = (Y r j : ℝ))
    (small : ∀ j ∈ T, 16*(∑ r, |(Y r j : ℝ)|) < (2*(h : ℝ)-T.card)^2) :
    ∀ i j, ∃ z : ℤ, K i j = (z : ℝ) := by
  apply restore_integral T R K symm test totals
  intro i hi j hj
  exact ⟨_, ColumnRank.sparse_target (x := fun k => K k j) (b := fun r => Y r j)
    overlap size gap (restricted j hj) (small j hj) i hi⟩

#print axioms Erdos614.Odd.correction_integral

end Erdos614.Odd
