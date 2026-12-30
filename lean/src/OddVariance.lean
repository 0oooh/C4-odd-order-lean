module

public import Mathlib

/-!
# Finite excess estimates for the odd-parameter argument

A weighted Cauchy inequality for a + 16 b replaces subtraction of the mean.
This keeps all the estimates in natural numbers. Here the disjoint vectors
a and b are the positive and negative parts of the degree deficiency.
-/

public section
namespace Erdos614.Odd
open Finset

variable {ι : Type*} [Fintype ι]

/-- Cauchy on the two disjoint supports, with an integer weight. -/
theorem mixed_moment {q : ℕ} (hn : Fintype.card ι = q^2 + q)
    {a b : ι → ℕ} (hab : ∀ i, a i * b i = 0) :
    ((∑ i, a i) + 16 * ∑ i, b i)^2 ≤
      (q^2 + q) * ((∑ i, a i ^ 2) + 256 * ∑ i, b i ^ 2) := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => 1)
    (fun i => a i + 16 * b i)
  have h (i : ι) : (a i + 16 * b i)^2 = a i ^ 2 + 256 * b i ^ 2 := by
    linarith only [hab i]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, card_univ, hn,
    h, sum_add_distrib, ← mul_sum] using hh

/-- The two second moments are denoted by A and B. -/
theorem excess_scalar {q a b A B : ℕ} (hq : 2048 ≤ q)
    (ha : b ≤ a) (hw : a ≤ b + 2*q) (hB : b ≤ B)
    (hs : A + B ≤ 4*q^2)
    (ht : q^2 * B ≤ a^2 + q*A)
    (hc : (a + 16*b)^2 ≤ (q^2 + q) * (A + 256*B)) :
    b ≤ 14*q ∧ B ≤ 14*q := by
  have hA : A ≤ 4*q^2 := by omega
  have hbb : B ≤ 4*q^2 := by omega
  have hb := hB.trans hbb
  have h1 : q^2 * B ≤ b^2 + 24*q^3 := by
    linarith only [ht, Nat.pow_le_pow_left hw 2, Nat.mul_le_mul_left q hb,
      Nat.mul_le_mul_left q hA, Nat.mul_le_mul_left (q^2) (show 1 ≤ q by omega)]
  have h2 : 33 * b^2 ≤ 4*q^4 + 7172*q^3 := by
    linarith only [hc, Nat.pow_le_pow_left (Nat.add_le_add_right ha (16*b)) 2,
      h1, Nat.mul_le_mul_left q hbb, Nat.mul_le_mul_left (q^2+q) hA]
  have h3 : 2*b ≤ q^2 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h.le 2
    linarith only [h2, hp, Nat.mul_le_mul_left (q^3) hq,
      show 0 < q^4 by have : 0 < q := by omega
                      positivity]
  have h4 : q^2 * B ≤ b^2 + 7*q^3 := by
    linarith only [ht, Nat.pow_le_pow_left hw 2, Nat.mul_le_mul_left q h3,
      Nat.mul_le_mul_left q hA, Nat.mul_le_mul_left (q^2) (show 4 ≤ q by omega)]
  have h5 : B ≤ 14*q := by
    have hq0 : 0 < q := by omega
    apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    linarith only [h4, Nat.mul_le_mul_left b h3, Nat.mul_le_mul_left (q^2) hB]
  exact ⟨hB.trans h5, h5⟩

/-- Lines 110–129 of the draft, with an explicit threshold and constant. -/
theorem excess_bound {q : ℕ} (hn : Fintype.card ι = q^2 + q) (hq : 2048 ≤ q)
    {a b : ι → ℕ} (hab : ∀ i, a i * b i = 0)
    (ha : ∑ i, b i ≤ ∑ i, a i) (hw : ∑ i, a i ≤ (∑ i, b i) + 2*q)
    (hs : (∑ i, a i ^ 2) + (∑ i, b i ^ 2) ≤ 4*q^2)
    (ht : q^2 * (∑ i, b i ^ 2) ≤ (∑ i, a i)^2 + q * ∑ i, a i ^ 2) :
    (∑ i, b i) ≤ 14*q ∧ (∑ i, b i ^ 2) ≤ 14*q := by
  apply excess_scalar hq ha hw _ hs ht (mixed_moment hn hab)
  exact sum_le_sum fun i _ => Nat.le_self_pow (by decide) (b i)

/-- The parity inequality and the second moment over low vertices exclude
positive excess. C counts full vertices with no missing partner, D is the
weighted number of incidences outside the low set, and F counts the rest. -/
theorem eliminate_excess {q b B C D F : ℕ} (hq : 65536 ≤ q)
    (hb : b ≤ 14*q) (hB : B ≤ 14*q)
    (hpar : 2*q + 2*D ≤ 2*C + 5*b)
    (hcover : b*C ≤ D)
    (hcount : q*b ≤ D + F)
    (hsq : F^2 ≤ (b + 2*q)*(b^2 + 16*q*B)) :
    b = 0 := by
  by_contra! h
  have hp : 1 ≤ b := by omega
  have hD : C ≤ D := by linarith only [Nat.mul_le_mul_right C hp, hcover]
  have h1 : 2*q ≤ 5*b := by omega
  have hC : C ≤ 5 := by
    by_contra! h
    linarith only [hcover, hpar, Nat.mul_le_mul_right C (show 2 ≤ b by omega),
      Nat.mul_le_mul_left b h, hq]
  have h2 : D ≤ 38*q := by omega
  have h3 : F^2 ≤ 6720*q^3 := by
    have t := Nat.mul_le_mul (Nat.add_le_add_right hb (2*q))
      (Nat.add_le_add (Nat.pow_le_pow_left hb 2) (Nat.mul_le_mul_left (16*q) hB))
    linarith only [hsq, t]
  have h4 : q^2 ≤ 3*F := by
    linarith only [hcount, Nat.mul_le_mul_left q h1, h2, Nat.mul_le_mul_left q hq]
  have hq0 : 0 < q := by omega
  linarith only [Nat.pow_le_pow_left h4 2, h3, Nat.mul_le_mul_left (q^3) hq,
    show 0 < q^3 by positivity]

open scoped Classical

private lemma row_swap (G : SimpleGraph ι) (f g : ι → ℕ) :
    (∑ i, f i * ∑ j ∈ G.neighborFinset i, g j) =
    ∑ j, g j * ∑ i ∈ G.neighborFinset j, f i := by
  have row (w : ι → ℕ) (i : ι) : (∑ j ∈ G.neighborFinset i, w j) =
      ∑ j, if G.Adj i j then w j else 0 := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  simp_rw [row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp [G.adj_comm i j, mul_comm]

/-- Squared weighted row sums with at most one common neighbor off the diagonal.
The degree bound is required only on the support of the weights. -/
theorem weighted_rows (G : SimpleGraph ι) {d : ℕ} (w : ι → ℕ)
    (hc : ∀ i j : ι, i ≠ j → Fintype.card (G.commonNeighbors i j) ≤ 1)
    (hd : ∀ i, 0 < w i → G.degree i ≤ d) :
    (∑ i, (∑ j ∈ G.neighborFinset i, w j)^2) ≤
      (∑ i, w i)^2 + d * ∑ i, w i ^ 2 := by
  have step (i : ι) (hi : 0 < w i) :
      (∑ v ∈ G.neighborFinset i, ∑ j ∈ G.neighborFinset v, w j) ≤
        (∑ j, w j) + d * w i := by
    have row (v : ι) : (∑ j ∈ G.neighborFinset v, w j) =
        ∑ j, if G.Adj j v then w j else 0 := by
      rw [← sum_filter]
      congr 1
      ext j
      simp [G.adj_comm v j]
    simp_rw [row]
    rw [sum_comm]
    calc
      _ ≤ ∑ j, (w j + if i = j then d * w j else 0) := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
        by_cases h : i = j
        · subst j
          rw [ite_eq_left rfl]
          have hcard := (card_filter_le (G.neighborFinset i) (fun v => G.Adj i v)).trans
            ((G.card_neighborFinset_eq_degree i).le.trans (hd i hi))
          exact (Nat.mul_le_mul_right _ hcard).trans (Nat.le_add_left _ _)
        · rw [ite_eq_right h, add_zero]
          have e : ((G.neighborFinset i).filter fun v => G.Adj j v) =
              (G.commonNeighbors i j).toFinset := by
            ext
            simp [SimpleGraph.mem_commonNeighbors]
          rw [e, Set.toFinset_card]
          exact (Nat.mul_le_mul_right _ (hc i j h)).trans (one_mul _).le
      _ = _ := by simp [sum_add_distrib]
  simp_rw [pow_two]
  rw [row_swap G (fun i => ∑ j ∈ G.neighborFinset i, w j) w, sum_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · exact (Nat.mul_le_mul_left (w i) (step i (Nat.pos_of_ne_zero hi))).trans (by
      exact le_of_eq (by ring))

/-- The excess incidences split into those inside and outside the low set. -/
theorem split_excess (G : SimpleGraph ι) (L : Finset ι) (b : ι → ℕ) :
    (∑ i, b i * G.degree i) =
    (∑ i, b i * ((G.neighborFinset i) \ L).card) +
      ∑ v ∈ L, ∑ i ∈ G.neighborFinset v, b i := by
  have e (i : ι) : (∑ v ∈ G.neighborFinset i, if v ∈ L then 1 else 0) =
      (G.neighborFinset i ∩ L).card := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  have z := row_swap G (fun v => if v ∈ L then 1 else 0) b
  simp_rw [e, ite_mul, one_mul, zero_mul] at z
  rw [← sum_filter, filter_mem_eq_inter, univ_inter] at z
  rw [z, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree cap in the presence of a parity estimate and a set of C vertices
seen by every vertex of positive excess. The local inequality follows from
the missing-pair row sum, and the full second moment from the total budget. -/
theorem degree_cap (G : SimpleGraph ι) {q C : ℕ} {a b : ι → ℕ} {L : Finset ι}
    (hn : Fintype.card ι = q^2 + q) (hq : 65536 ≤ q)
    (hc : ∀ i j : ι, i ≠ j → Fintype.card (G.commonNeighbors i j) ≤ 1)
    (hd : ∀ i, G.degree i + a i = q + 1 + b i)
    (hab : ∀ i, a i * b i = 0)
    (hL : ∀ i, i ∈ L ↔ 0 < a i)
    (ha : ∑ i, b i ≤ ∑ i, a i) (hw : ∑ i, a i ≤ (∑ i, b i) + 2*q)
    (hs : (∑ i, a i ^ 2) + (∑ i, b i ^ 2) ≤ 4*q^2)
    (hlocal : ∀ i, q*b i ≤ ∑ j ∈ G.neighborFinset i, a j)
    (hcover : ∀ i, 0 < b i → C ≤ ((G.neighborFinset i) \ L).card)
    (hpar : 2*q + 2*(∑ i, b i * ((G.neighborFinset i) \ L).card) ≤
      2*C + 5*(∑ i, b i)) :
    ∀ i, G.degree i ≤ q + 1 := by
  have ht : q^2 * (∑ i, b i ^ 2) ≤ (∑ i, a i)^2 + q * ∑ i, a i ^ 2 := by
    apply le_trans _ (weighted_rows G a hc (d := q) ?_)
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (hlocal i) 2
    · intro i hi
      have h := (Nat.mul_eq_zero.mp (hab i)).resolve_left hi.ne'
      have := hd i
      omega
  obtain ⟨hb, hB⟩ := excess_bound hn (by omega) hab ha hw hs ht
  have point (i : ι) : b i ≤ ∑ j, b j :=
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bound : (∑ i, b i) = 0 := by
    apply eliminate_excess (F := ∑ v ∈ L, ∑ j ∈ G.neighborFinset v, b j) hq hb hB hpar
    · rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rcases Nat.eq_zero_or_pos (b i) with h | h
      · simp [h]
      · exact Nat.mul_le_mul_left _ (hcover i h)
    · rw [← split_excess, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_comm]
      rcases Nat.eq_zero_or_pos (b i) with h | h
      · simp [h]
      · apply Nat.mul_le_mul_left
        have e := (Nat.mul_eq_zero.mp (hab i)).resolve_right h.ne'
        have := hd i
        omega
    · have hsize : L.card ≤ (∑ i, b i) + 2*q := by
        calc
          _ = ∑ _i ∈ L, 1 := by simp
          _ ≤ ∑ i ∈ L, a i := sum_le_sum fun i hi => (hL i).mp hi
          _ ≤ ∑ i, a i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ _ := hw
      have hdeg (i : ι) (_ : 0 < b i) : G.degree i ≤ 16*q := by
        have := hd i
        have := point i
        omega
      have hs' := weighted_rows G b hc hdeg
      have cs := sum_mul_sq_le_sq_mul_sq L (fun _ => 1)
        (fun v => ∑ i ∈ G.neighborFinset v, b i)
      simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
      exact cs.trans (Nat.mul_le_mul hsize
        ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hs'))
  intro i
  have := hd i
  have := point i
  omega

#print axioms split_excess
#print axioms degree_cap
#print axioms weighted_rows
#print axioms mixed_moment
#print axioms excess_scalar
#print axioms excess_bound
#print axioms eliminate_excess
end Erdos614.Odd
