module
public import OddPlaneBudget

/-!
# Private rows without a large complete-row assumption

For a nonempty small set B of columns with no degree in R reaching
|B|, support gives |C| ≤ 1 + (|B|−1)(q+1). Almost all the incidences
of B must lie outside R. Counting them with multiplicities and charging
the column deficiencies against the same budget gives a contradiction.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem thin_peel (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (hw : W G q ≤ (q:ℤ)-1) (hc : 4194304 * (C G q).card ≤ n)
    (hd : (denseOutside G q).card ≤ 10^44)
    (B : Finset (Fin n)) (hb : B.Nonempty) (hs : B.card ≤ 10^48) :
    ∃ i ∈ B, B.card ≤ (G.neighborFinset i ∩ R G q).card := by
  by_contra! none
  obtain ⟨v,hv⟩ := hb
  have hc' : (C G q).card + q ≤ B.card * (q+1) := by
    have ub := uniform_support G q hf hn cap v
    have lo := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt (none v hv))
    linarith only [ub,lo]
  let Z := (R G q)ᶜ
  let f := fun i : Fin n => if i ∈ Z then (1:ℤ) else 0
  have row (i : Fin n) (hi : i ∈ B) :
      (q:ℤ)+1-B.card-delta G q i ≤ ∑ j ∈ G.neighborFinset i, f j := by
    simp only [f,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    have degree : (G.neighborFinset i ∩ Z).card +
        (G.neighborFinset i ∩ R G q).card = G.degree i := by
      rw [show G.neighborFinset i ∩ Z = G.neighborFinset i \ R G q by ext; simp [Z],
        card_sdiff_add_card_inter,SimpleGraph.card_neighborFinset_eq_degree]
    unfold delta
    have := none i hi
    omega
  have lower := sum_le_sum row
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at lower
  have total : (∑ j ∈ B.biUnion (fun i => G.neighborFinset i), f j) ≤ (Z.card:ℤ) := by
    simp only [f,← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card inter_subset_right
  have overlap := weighted_overlap G 1 hf f (by intro i; unfold f; split <;> norm_num) B
  rw [Nat.cast_one, mul_one] at overlap
  have charge := thin_outside G q hf hn cap (by omega) hw hc B
  change (Z.card:ℤ) + _ ≤ _ at charge
  have sq := Nat.pow_le_pow_left hs 2
  zify at hc' hd hs hq sq
  linarith only [lower,total,overlap,charge,hc',hd,hs,hq,sq]

#print axioms thin_peel
end
end Erdos614.Odd.Plane
