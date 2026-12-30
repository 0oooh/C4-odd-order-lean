module
public import OddSmallRows
public import OddPlaneCount

/-!
# A plane-order budget in the overfull case

When W ≤ q−1, the high-row slack E and the excess deficiency of any
set of columns both come out of the excess of |C| over q.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem thin_budget (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ (q:ℤ)-1) (B : Finset (Fin n)) :
    (q:ℤ)+2+profileE G q+(∑ i ∈ B, delta G q i) ≤ (C G q).card+B.card := by
  have ident := Small.high_mass_identity G q cap
  have eq : (lowSet G q)ᶜ = H G q := by
    ext i
    simp only [mem_compl,mem_lowSet,mem_H]
    have := cap i
    omega
  rw [eq] at ident
  have count : ((L G q).card:ℤ)+(H G q).card = (q:ℤ)^2+q+1 := by
    exact_mod_cast (split_plane G q cap).1.trans hn
  have sq : (∑ i ∈ B, delta G q i) - B.card ≤ (∑ i, delta G q i ^ 2) - W G q := by
    rw [← sum_delta G q,← sum_sub_distrib]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := B) (f := fun i => delta G q i ^ 2 - delta G q i) ?_)
    · rw [show (B.card:ℤ) = ∑ _i ∈ B, (1:ℤ) by simp,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by linarith only [sq_nonneg (delta G q i - 1)]
    · intro i
      have := delta_nonneg cap i
      rcases eq_or_lt_of_le this with eq|pos
      · rw [← eq]; norm_num
      have hi : 0 ≤ delta G q i - 1 := by omega
      linarith only [mul_nonneg this hi]
  have h1 := (high_budget G q hf hn cap).2
  have h2 := low_size G q cap
  have h3 := mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg q)
  unfold C L at *
  linarith only [h1,h2,h3,ident,count,sq,hw]

theorem thin_outside (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (hw : W G q ≤ (q:ℤ)-1) (hc : 4194304 * (C G q).card ≤ n)
    (B : Finset (Fin n)) :
    ((R G q)ᶜ.card:ℤ) + (∑ i ∈ B, delta G q i) ≤
      (C G q).card + 16 + (denseOutside G q).card + B.card := by
  have := thin_charge G q hf hn cap hq hw hc
  have := thin_budget G q hf hn cap hw B
  have := (split_plane G q cap).2
  have := low_size G q cap
  omega

#print axioms thin_budget
#print axioms thin_outside
end
end Erdos614.Odd.Plane
