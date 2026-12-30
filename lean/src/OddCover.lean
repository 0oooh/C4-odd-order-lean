module

public import OddPacking

/-!
# The first low-vertex covering estimate

For a degree-q center x, use x and the low vertices missing x as S.
A full-degree vertex contributes one usable incidence when it has
exactly one neighbor in S. This gives an explicit form of (C).
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def selected (x : Fin n) :=
  insert x (univ.filter fun y => G.degree y ≤ q ∧ U G x y ≠ 0)

def highMiss (x : Fin n) :=
  univ.filter fun y => G.degree y = q+1 ∧ U G x y ≠ 0

def sigma (x : Fin n) : ℤ := ∑ v ∈ G.neighborFinset x, delta G q v

def hits (S : Finset (Fin n)) (i : Fin n) := (S.filter (G.Adj i)).card

def good (S : Finset (Fin n)) :=
  univ.filter fun i => G.degree i = q+1 ∧ hits G S i = 1

/-- Equivalent to δᵧ plus the number of neighbors that are low or
full with at least two hits, for y ∈ S under the degree cap. -/
def B (S : Finset (Fin n)) (y : Fin n) : ℤ :=
  (q : ℤ)+1 - hits G (good G q S) y

theorem selected_low {x : Fin n} (hx : G.degree x = q) {y : Fin n}
    (hy : y ∈ selected G q x) : G.degree y ≤ q := by
  rcases mem_insert.mp hy with rfl | hy
  · exact hx.le
  exact (mem_filter.mp hy).2.1

theorem selected_size (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {x : Fin n} (hx : G.degree x = q) :
    ((selected G q x).card : ℤ) + (highMiss G q x).card = q + sigma G q x := by
  have he (i : Fin n) : U G x i =
      (if G.degree i ≤ q ∧ U G x i ≠ 0 then (1 : ℤ) else 0) +
      (if G.degree i = q+1 ∧ U G x i ≠ 0 then (1 : ℤ) else 0) := by
    have hr : U G x i = 0 ∨ U G x i = 1 := by
      simp only [U, Matrix.of_apply, Witness.miss]
      omega
    have := cap i
    split <;> split <;> omega
  have hs := row G q free (by simpa [pow_two] using hn) x
  have hd : delta G q x = 1 := by unfold delta; omega
  rw [hd, mul_one, u] at hs
  rw [sum_congr rfl (fun i _ => he i)] at hs
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  unfold selected highMiss sigma
  rw [card_insert_of_notMem (by simp)]
  omega

private theorem symm_zero (i j : Fin n) : U G i j = 0 ↔ U G j i = 0 := by
  by_cases he : i = j
  · subst i; rfl
  rw [U_zero_iff he, U_zero_iff (Ne.symm he)]
  simp only [and_comm]

/-- Every uncovered full vertex sees one of the high misses of x. -/
theorem uncovered (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {x i : Fin n} (hx : G.degree x = q) (hi : G.degree i = q+1)
    (hz : hits G (selected G q x) i = 0) :
    i ∈ (highMiss G q x).biUnion (fun y => G.neighborFinset y) := by
  have he : ∀ y ∈ selected G q x, ¬ G.Adj i y :=
    filter_eq_empty_iff.mp (card_eq_zero.mp hz)
  have hix := he x (mem_insert_self _ _)
  have hc := commutator G q free i x
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply, ite_eq_right hix] at hc
  have hdx : delta G q x = 1 := by unfold delta; omega
  have hdi : delta G q i = 0 := by unfold delta; omega
  rw [hdx,hdi] at hc
  have hnon : 0 ≤ ∑ v ∈ G.neighborFinset x, U G i v := sum_nonneg fun _ _ => U_nonneg G _ _
  by_contra h
  have hs : (∑ y ∈ G.neighborFinset i, U G y x) = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [symm_zero]
    by_contra hm
    have hiy := (G.mem_neighborFinset i y).mp hy
    by_cases hd : G.degree y ≤ q
    · exact he y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hd,hm⟩)) hiy
    have hd' := cap y
    exact h (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, by omega, hm⟩,
      (G.mem_neighborFinset y i).mpr hiy.symm⟩)
  omega

theorem uncovered_card (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {x : Fin n} (hx : G.degree x = q) (hr : (highMiss G q x).card ≤ 1) :
    (univ.filter fun i => G.degree i = q+1 ∧ hits G (selected G q x) i = 0).card ≤ q+1 := by
  have h := card_biUnion_le_card_mul (highMiss G q x) (fun y => G.neighborFinset y) (q+1)
    (fun y _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact cap y)
  refine (card_le_card ?_).trans (h.trans ?_)
  · intro i hi
    exact uncovered G q free cap hx (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
  · simpa using Nat.mul_le_mul_right (q+1) hr

theorem transpose_hits (S T : Finset (Fin n)) :
    (∑ y ∈ S, hits G T y) = ∑ i ∈ T, hits G S i := by
  simp only [hits, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by rw [G.adj_comm y i]

theorem B_total (S : Finset (Fin n)) :
    (∑ y ∈ S, B G q S y) = (S.card : ℤ)*(q+1) - (good G q S).card := by
  have h : (∑ y ∈ S, hits G (good G q S) y) = (good G q S).card := by
    rw [transpose_hits]
    simpa using sum_const_nat (s := good G q S) (f := hits G S) (m := 1)
      (fun _ hi => (mem_filter.mp hi).2.2)
  simp only [B, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, h]

/-- The definition of B by subtraction equals the three terms in (C). -/
theorem B_eq (cap : ∀ i, G.degree i ≤ q+1) {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) :
    B G q S y = delta G q y +
      ((G.neighborFinset y).filter fun i => G.degree i ≤ q).card +
      ((G.neighborFinset y).filter fun i => G.degree i = q+1 ∧ 2 ≤ hits G S i).card := by
  have he : (good G q S).filter (G.Adj y) =
      (G.neighborFinset y).filter (fun i => G.degree i = q+1 ∧ hits G S i = 1) := by
    ext i
    simp [good, and_comm]
  have hc : G.degree y = hits G (good G q S) y +
      ((G.neighborFinset y).filter fun i => G.degree i ≤ q).card +
      ((G.neighborFinset y).filter fun i => G.degree i = q+1 ∧ 2 ≤ hits G S i).card := by
    rw [hits, he, ← SimpleGraph.card_neighborFinset_eq_degree, card_filter, card_filter,
      card_filter, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
    apply sum_congr rfl
    intro i hi
    have hp : 0 < hits G S i := card_pos.mpr
      ⟨y, mem_filter.mpr ⟨hy, ((G.mem_neighborFinset y i).mp hi).symm⟩⟩
    have := cap i
    split_ifs <;> omega
  unfold B delta
  omega

theorem C_count (cap : ∀ i, G.degree i ≤ q+1) (S : Finset (Fin n))
    (low : ∀ y ∈ S, G.degree y ≤ q)
    (hu : (univ.filter fun i => G.degree i = q+1 ∧ hits G S i = 0).card ≤ q+1) :
    (∑ y ∈ S, B G q S y) + 2*(n : ℤ) ≤
      (2*(q : ℤ)+1)*S.card + 2*(q+1 : ℤ) + 2*W G q := by
  have h (i : Fin n) : (2 : ℤ) ≤ (hits G S i : ℤ) +
      (if i ∈ good G q S then (1 : ℤ) else 0) +
      2*(if G.degree i = q+1 ∧ hits G S i = 0 then (1 : ℤ) else 0) +
      2*delta G q i := by
    simp only [good, mem_filter, mem_univ, true_and, delta]
    have := cap i
    split <;> split <;> omega
  have he := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, mul_one, filter_mem_eq_inter, univ_inter,
    sum_delta, ← Nat.cast_sum] at he
  have ht : (∑ i, hits G S i) ≤ S.card * q := by
    rw [transpose_hits]
    refine (sum_le_sum (fun y hy => show hits G univ y ≤ q from ?_)).trans ?_
    · rw [hits, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
      exact low y hy
    · simp
  have ht' : ((∑ i, hits G S i) : ℤ) ≤ (S.card : ℤ) * q := by exact_mod_cast ht
  have hu' : ((univ.filter fun i => G.degree i = q+1 ∧ hits G S i = 0).card : ℤ) ≤ q+1 := by
    exact_mod_cast hu
  rw [Nat.cast_sum] at he
  rw [B_total]
  linarith only [he,ht',hu']

theorem C (free : Sparse G 2) (hn : n = q^2+q) (cap : ∀ i, G.degree i ≤ q+1)
    {x : Fin n} (hx : G.degree x = q) (hr : (highMiss G q x).card ≤ 1)
    (hw : W G q ≤ 2*(q : ℤ)) :
    (∑ y ∈ selected G q x, B G q (selected G q x) y) ≤
      (2*(q : ℤ)+1)*sigma G q x + 5*q+2 := by
  have he := C_count G q cap (selected G q x) (fun _ hy => selected_low G q hx hy)
    (uncovered_card G q free cap hx hr)
  have hs : ((selected G q x).card : ℤ) ≤ q + sigma G q x := by
    have := selected_size G q free hn cap hx
    omega
  have en : (n : ℤ) = (q : ℤ)^2+q := by exact_mod_cast hn
  linarith only [he, hw, en, mul_le_mul_of_nonneg_left hs
    (show (0:ℤ) ≤ 2*(q : ℤ)+1 by positivity)]

#print axioms selected_size
#print axioms uncovered_card
#print axioms B_eq
#print axioms C_count
#print axioms C

end
end Erdos614.Odd.Cover
