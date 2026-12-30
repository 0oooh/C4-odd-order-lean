module
public import OddCap
public import OddCover
public import OddFramework

/-!
# Joined consequences for every odd counterexample above the degree cutoff

All hypotheses of necessary are graph hypotheses and the strict violation.
In particular, neither the plane-order theorem nor any asymptotic hypothesis
is needed to get the center and its exceptional-incidence budget.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset Cover
open scoped Classical

theorem necessary {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2=1) (hq : 65536 ≤ q)
    (high : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    (∀ i, G.degree i ≤ q+1) ∧ q+3 ≤ (completeRows G q).card ∧
    2 ≤ (P G q).card ∧
    ∃ x ∈ P G q, G.degree x = q ∧
      ((P G q).card : ℤ) * sigma G q x ≤ 2*(q : ℤ)-2 ∧
      ((selected G q x).card : ℤ) = q + sigma G q x ∧
      (∑ y ∈ selected G q x, B G q (selected G q x) y) ≤
        (2*(q : ℤ)+1)*sigma G q x + 5*q+2 := by
  have cap := odd_degree_cap G q free rfl odd hq high
  have many := initial_complete_rows G q free rfl odd hq high
  have cp := completeRows_le free rfl cap
  have two : 2 ≤ (P G q).card := by
    by_contra! h
    have hp := Nat.mul_le_mul_right q (show (P G q).card ≤ 1 by omega)
    omega
  have hw := (signed_budget G q free rfl high).2.1
  obtain ⟨x,hx,small⟩ := P_min free rfl cap (card_pos.mp (by omega))
  have deg := P_degree free rfl cap hx
  have zero : highMiss G q x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨_,d,hm⟩ := mem_filter.mp hy
    exact hm (P_no_high_miss free hx d)
  refine ⟨cap,many,two,x,hx,deg,small.trans hw,?_,?_⟩
  · simpa [zero] using selected_size G q free rfl cap deg
  exact C G q free rfl cap deg (by simp [zero]) (by omega)

#print axioms Erdos614.Odd.necessary

/-- Range of the low set. This turns the possible limiting ratios of
Section 3 into a direct consequence of the counterexample hypothesis. -/
theorem low_range {q : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2=1) (hq : 65536 ≤ q)
    (high : q*(q+1)^2 < 2*G.edgeFinset.card + 2*q) :
    q ≤ (lowSet G q).card ∧ (lowSet G q).card + 2 ≤ 2*q := by
  obtain ⟨cap,_,_,x,_,deg,_,size,_⟩ := necessary free odd hq high
  have sub : selected G q x ⊆ lowSet G q := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,selected_low G q deg hy⟩
  have hpos : 0 ≤ sigma G q x := sum_nonneg fun i _ => delta_nonneg cap i
  have h1 : ((lowSet G q).card : ℤ) ≤ W G q := by
    rw [← sum_delta]
    calc
      _ = ∑ _i ∈ lowSet G q, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ lowSet G q, delta G q i := by
        refine sum_le_sum fun i hi => ?_
        have h : G.degree i ≤ q := (mem_filter.mp hi).2
        unfold delta
        omega
      _ ≤ ∑ i, delta G q i :=
        sum_le_univ_sum_of_nonneg fun i => delta_nonneg cap i
  have := card_le_card sub
  have := (signed_budget G q free rfl high).2.1
  omega

/-- If P itself is close to q, no further extraction is necessary.
The conclusion uses the plane-order graph bound and the local stability
hypothesis, both explicit. -/
theorem near_P {q B L : ℕ} {G : SimpleGraph (Fin (q^2+q))}
    (free : Sparse G 2) (odd : q%2=1) (hq : 65536 ≤ q)
    (bound : PlaneBound q) (stability : PlaneMin q B L)
    (large : q ≤ (P G q).card+B) (enough : L*q ≤ (completeRows G q).card) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  by_contra! high
  have cap := odd_degree_cap G q free rfl odd hq high
  exact (not_lt_of_ge (transfer bound stability free cap
    (P_packing free rfl cap large enough))) high

#print axioms Erdos614.Odd.low_range
#print axioms Erdos614.Odd.near_P

end Erdos614.Odd
