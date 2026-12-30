module
public import Mathlib

/-!
# A finite cancellation test for the correction at plane order

Columns are indexed by low vertices. Each unordered pair is counted
in both orientations. Positive supports omit the diagonal.
-/
@[expose] public section
namespace Erdos614.Odd.Signs
open Finset
open scoped Classical
variable {ι ρ : Type} [Fintype ι]

omit [Fintype ι] in
/-- If K(i,j) is negative, every high row meeting i needs a different
positive index in column j. One of those indices may be j. -/
theorem charge (H : ι → Finset ρ) (P : Finset ι) (i j : ι)
    (overlap : ∀ k, k ≠ i → (H i ∩ H k).card ≤ 1)
    (cancel : ∀ r ∈ H i, ∃ k ∈ insert j P, k ≠ i ∧ r ∈ H k) :
    (H i).card ≤ P.card + 1 := by
  let _ : Nonempty ι := ⟨i⟩
  choose! f hf using cancel
  have sub : Set.MapsTo f ↑(H i) ↑(insert j P) := fun r hr => (hf r hr).1
  have inj : Set.InjOn f ↑(H i) := by
    intro r hr s hs h
    apply card_le_one.mp (overlap (f r) (hf r hr).2.1)
    · exact mem_inter.mpr ⟨hr,(hf r hr).2.2⟩
    · exact mem_inter.mpr ⟨hs,by rw [h]; exact (hf s hs).2.2⟩
  exact (card_le_card_of_injOn f sub inj).trans (card_insert_le _ _)

/-- A bounded set B meets every negative pair. At most |S||B|
ordered pairs have a specified coordinate in B. -/
theorem no_negative (N P : ι → Finset ι) (B : Finset ι) (b m : ℕ)
    (symm : ∀ i j, i ∈ N j → j ∈ N i)
    (hit : ∀ i j, i ∈ N j → i ∈ B ∨ j ∈ B)
    (cost : ∀ i j, i ∈ N j → m ≤ (P j).card + 1)
    (budget : (∑ j, (P j).card) ≤ (∑ j, (N j).card) + 2*b)
    (large : 2*B.card + 2*b + 1 < m) : ∀ j, N j = ∅ := by
  let S := univ.filter fun j => (N j).Nonempty
  have mem (j) : j ∈ S ↔ (N j).Nonempty := by simp [S]
  have le (j : ι) : (N j).card ≤
      (if j ∈ B then S.card else 0) + (if j ∈ S then B.card else 0) := by
    by_cases hj : j ∈ B
    · rw [ite_eq_left hj]
      exact (card_le_card (show N j ⊆ S from fun i hi =>
        (mem i).mpr ⟨j,symm i j hi⟩)).trans (Nat.le_add_right _ _)
    rw [ite_eq_right hj,zero_add]
    split
    · exact card_le_card fun i hi => (hit i j hi).resolve_right hj
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp (mt (mem j).mpr h),card_empty]
  have total := sum_le_sum (s := univ) (fun j _ => le j)
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have lo : S.card * m ≤ (∑ j, (P j).card) + S.card := by
    have h := sum_le_sum (s := S) (fun j hj => by
      obtain ⟨i,hi⟩ := (mem j).mp hj
      exact cost i j hi)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (Nat.add_le_add_right
      (sum_le_univ_sum_of_nonneg fun j => Nat.zero_le (P j).card) _)
  intro j
  by_contra h
  have pos : 0 < S.card := card_pos.mpr ⟨j,(mem j).mpr (nonempty_iff_ne_empty.mpr h)⟩
  have strict := Nat.mul_lt_mul_of_pos_left large pos
  have bnd := Nat.mul_le_mul_left (2*b) (show 1 ≤ S.card from pos)
  nlinarith

#print axioms Erdos614.Odd.Signs.charge
#print axioms Erdos614.Odd.Signs.no_negative

/-- A fixed cutoff suffices for the rounding threshold. The loss
parameter includes the bounded row deletions and the surplus columns. -/
theorem fixed_cutoff {q h s w d loss mass : ℝ} (hq : 0 < q)
    (hw : 64*w ≤ q^2) (hd : 32*d ≤ q) (hy : mass ≤ q*d + w)
    (small : 40*loss ≤ q) (gap : 9*q ≤ 10*(2*h-s+loss)) :
    s < 2*h ∧ 16*mass < (2*h-s)^2 := by
  have hl : 7*q ≤ 8*(2*h-s) := by linarith
  constructor
  · linarith
  have hsq : (7*q)^2 ≤ (8*(2*h-s))^2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  nlinarith [mul_le_mul_of_nonneg_left hd hq.le, sq_pos_of_pos hq]

/-- A single-graph form of the exception split in (13). -/
theorem split_exception {a t q u v : ℕ} (ht : q ≤ 2*t)
    (ha : a ≤ t) (hp : (t-a)*(a-u) ≤ q*v) :
    (2*a ≤ t → a ≤ u+4*v) ∧ (t ≤ 2*a → t-a ≤ u+4*v) := by
  by_cases zero : t = 0
  · omega
  constructor
  · intro h
    by_contra! hbad
    have hs := Nat.mul_lt_mul_of_pos_left
      (show 4*v < a-u by omega) (show 0 < t-a by omega)
    nlinarith [Nat.mul_le_mul_right v (show q ≤ 4*(t-a) by omega)]
  intro h
  by_contra! hbad
  have hs := Nat.mul_lt_mul_of_pos_left (show u+4*v < t-a by omega)
    (show 0 < a by omega)
  have h₁ := Nat.mul_le_mul_right u (show t-a ≤ a by omega)
  have h₂ := Nat.mul_le_mul_right v (show q ≤ 4*a by omega)
  have h₃ : a-u+u = a := by omega
  nlinarith [congrArg (fun x => (t-a)*x) h₃]

#print axioms Erdos614.Odd.Signs.fixed_cutoff
#print axioms Erdos614.Odd.Signs.split_exception

end Erdos614.Odd.Signs
