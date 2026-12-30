module
public import OddCorrection
public import OddPrivate
public import OddSigns

/-!
# Integrality from the full row system

The tests after row deletion are derived here. The inputs concern
the original incidences H, the symmetric correction K, its integer
totals Y and the finite size bounds preceding §4.3.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset Matrix
open scoped Classical

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

theorem integral_of_supports (H : ι → Finset ρ) (B : Finset ι)
    (K : Matrix ι ι ℝ) (Y : Matrix ρ ι ℤ) (symm : Kᵀ = K)
    (overlap : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1)
    (testSize : ∀ i ∈ B, B.card ≤ (H i).card)
    {h : ℕ} (size : ∀ i ∉ B, h + B.card ≤ (H i).card)
    (totals : ∀ r j, ∑ i with r ∈ H i, K i j = (Y r j : ℝ))
    {q w loss : ℝ} (hq : 0 < q) (hw : 64*w ≤ q^2)
    (small : 40*loss ≤ q)
    (gap : 9*q ≤ 10*(2*(h : ℝ) - Fintype.card ι + loss))
    (mass : ∀ j ∉ B, ∑ r, |(Y r j : ℝ)| ≤ q*(q/32)+w) :
    ∀ i j, ∃ z : ℤ, K i j = (z : ℝ) := by
  let T := Bᶜ
  let R (r : ρ) := univ.filter fun i => r ∈ H i
  let D := B.biUnion H
  let S (i : ι) := H i \ D
  let Z : Matrix ρ ι ℤ := Matrix.of fun r j => if r ∈ D then 0 else Y r j
  have gg : 9*q ≤ 10*(2*(h : ℝ) - T.card + loss) := by
    have count : (T.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ T
    linarith
  have gg' : T.card < 2*h := by
    have g : (T.card : ℝ) < 2*(h : ℝ) := by linarith
    exact_mod_cast g
  have mem (i) : i ∈ T ↔ i ∉ B := mem_compl
  refine correction_integral T R K symm ?_ (fun r j => ⟨Y r j, totals r j⟩)
    S Z ?_ ?_ gg' ?_ ?_
  · intro i hi
    have hib : i ∈ B := by simpa [mem] using hi
    obtain ⟨r,hr,priv⟩ := private_row overlap hib (testSize i hib)
    refine ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,?_⟩
    intro j hj
    obtain ⟨ne,hjr⟩ := mem_erase.mp hj
    exact (mem j).mpr fun hjb => priv j hjb ne (mem_filter.mp hjr).2
  · intro i _ j _ ne
    exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
      (overlap i j ne)
  · intro i hi
    have h₁ := rows_retained overlap ((mem i).mp hi)
    exact Nat.le_of_add_le_add_right ((size i ((mem i).mp hi)).trans h₁)
  · intro j _ r
    by_cases hr : r ∈ D
    · simp [S,Z,hr]
    have e : (T.filter fun i => r ∈ S i) = (univ.filter fun i => r ∈ H i) := by
      ext i
      simp only [mem_filter,mem,S,mem_sdiff,hr,not_false_eq_true,and_true,mem_univ,true_and]
      exact and_iff_right_of_imp fun h hi => hr (mem_biUnion.mpr ⟨i,hi,h⟩)
    rw [e,totals]
    simp [Z,hr]
  · intro j hj
    have mm : ∑ r, |(Z r j : ℝ)| ≤ q*(q/32)+w := by
      refine le_trans (sum_le_sum fun r _ => ?_) (mass j ((mem j).mp hj))
      by_cases hr : r ∈ D <;> simp [Z,hr]
    exact (Signs.fixed_cutoff hq hw (by linarith : 32*(q/32) ≤ q) mm small gg).2

#print axioms Erdos614.Odd.integral_of_supports

/-- The rank test of §4.2 with the exceptional columns restored.
The domain consists of all columns in the proposed relation. -/
theorem rank_of_supports (H : ι → Finset ρ) (B : Finset ι)
    (overlap : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1)
    (testSize : ∀ i ∈ B, B.card ≤ (H i).card)
    {h : ℕ} (size : ∀ i ∉ B, h + B.card ≤ (H i).card)
    (gap : Fintype.card ι < 2*h)
    (A : Matrix ρ ι ℝ) (entries : ∀ r i, A r i = if r ∈ H i then 1 else 0) :
    Function.Injective A.mulVec := by
  intro x y e
  have sub : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  have rows (r : ρ) : ∑ i ∈ univ with r ∈ H i, (x-y) i = 0 := by
    have hr := congrFun sub r
    simpa only [mulVec,dotProduct,entries,sum_filter,ite_mul,one_mul,zero_mul,Pi.zero_apply] using hr
  let T := Bᶜ
  let D := B.biUnion H
  let S (i : ι) := H i \ D
  have mem (i) : i ∈ T ↔ i ∉ B := mem_compl
  have zero (r : ρ) : ∑ i ∈ T with r ∈ S i, (x-y) i = 0 := by
    by_cases hr : r ∈ D
    · simp [S,hr]
    have eq : (T.filter fun i => r ∈ S i) = (univ.filter fun i => r ∈ H i) := by
      ext i
      simp only [mem_filter,mem,S,mem_sdiff,hr,not_false_eq_true,and_true,mem_univ,true_and]
      exact and_iff_right_of_imp fun h hi => hr (mem_biUnion.mpr ⟨i,hi,h⟩)
    rw [eq,rows]
  have sz (i) (hi : i ∈ T) : h ≤ (S i).card :=
    Nat.le_of_add_le_add_right ((size i ((mem i).mp hi)).trans
      (rows_retained overlap ((mem i).mp hi)))
  have vanish := ColumnRank.full_rank (T := T) (S := S)
    (fun i _ j _ ne => (card_le_card
       (inter_subset_inter sdiff_subset sdiff_subset)).trans (overlap i j ne))
    sz (lt_of_le_of_lt (card_le_univ T) gap) zero
  apply sub_eq_zero.mp
  funext i
  by_cases hi : i ∈ B
  · obtain ⟨r,hr,priv⟩ := private_row overlap hi (testSize i hi)
    have row := rows r
    rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hr⟩)] at row
    · exact row
    · intro j hj ne
      exact vanish j ((mem j).mpr fun hjb => priv j hjb ne (mem_filter.mp hj).2)
  exact vanish i ((mem i).mpr hi)

#print axioms Erdos614.Odd.rank_of_supports

/-- Incidence rank, correction and the integral lift as one implication.
Here A is the high-by-low incidence block, B is the set of exceptions
and Y is the integer high-by-low missing-pair block. -/
theorem integer_correction (H : ι → Finset ρ) (B : Finset ι)
    (A : Matrix ρ ι ℝ) (entries : ∀ r i, A r i = if r ∈ H i then 1 else 0)
    (Y : Matrix ρ ι ℤ) (δ : ι → ℝ)
    (comm : A*(Y.map Int.cast)ᵀ = Y.map Int.cast * Aᵀ)
    (sums : Y.map Int.cast *ᵥ (fun _ => (1 : ℝ)) = A *ᵥ δ)
    (overlap : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1)
    (testSize : ∀ i ∈ B, B.card ≤ (H i).card)
    {h : ℕ} (size : ∀ i ∉ B, h + B.card ≤ (H i).card)
    {q w loss : ℝ} (hq : 0 < q) (hw : 64*w ≤ q^2)
    (small : 40*loss ≤ q)
    (gap : 9*q ≤ 10*(2*(h : ℝ) - Fintype.card ι + loss))
    (mass : ∀ j ∉ B, ∑ r, |(Y r j : ℝ)| ≤ q*(q/32)+w) :
    ∃! K : Matrix ι ι ℝ, (A*K = Y.map Int.cast ∧ Kᵀ = K ∧ K *ᵥ (fun _ => 1) = δ) ∧
      ∀ i j, ∃ z : ℤ, K i j = (z : ℝ) := by
  have gg : Fintype.card ι < 2*h := by
    have g : (Fintype.card ι : ℝ) < 2*(h : ℝ) := by linarith
    exact_mod_cast g
  have inj := rank_of_supports H B overlap testSize size gg A entries
  obtain ⟨K,hK,uniq⟩ := correction A (Y.map Int.cast) inj comm δ sums
  have rows (r : ρ) (j : ι) : ∑ i with r ∈ H i, K i j = (Y r j : ℝ) := by
    have e := congrArg (fun M : Matrix ρ ι ℝ => M r j) hK.1
    simpa only [Matrix.mul_apply,Matrix.map_apply,entries,sum_filter,ite_mul,one_mul,zero_mul] using e
  exact ⟨K, ⟨hK, integral_of_supports H B K Y hK.2.1 overlap testSize size rows
    hq hw small gap mass⟩, fun L hL => uniq L hL.1⟩

#print axioms Erdos614.Odd.integer_correction

end Erdos614.Odd
