module
public import OddPlaneCount

/-!
# Controlling rows with many neighbors outside R

The second moment first bounds the number of dense rows as a fraction
of the size of the complement. After the linear estimate for this size,
the same moment yields an absolute bound on the number of dense rows.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem dense_moment (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1) :
    9 * (denseOutside G q).card * q^2 ≤
      16 * ((R G q)ᶜ.card^2 + (q+1)*(R G q)ᶜ.card) := by
  let S := (R G q)ᶜ
  let w (i : Fin n) : ℕ := if i ∈ S then 1 else 0
  have h := weighted_rows G (d := q+1) w
    (fun _ _ ne => codegree_bound G (by decide) hf ne) (fun i _ => cap i)
  have c (T : Finset (Fin n)) : ∑ i ∈ T, w i = (T ∩ S).card := by
    simp only [w, ← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
  have sq (i : Fin n) : w i ^ 2 = w i := by unfold w; split <;> simp
  simp_rw [sq,c,univ_inter] at h
  let D := denseOutside G q
  have lo : D.card * (3*q)^2 ≤ ∑ i ∈ D, 4^2*(G.neighborFinset i ∩ S).card^2 := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (mem_filter.mp hi).2 2
  rw [← mul_sum] at lo
  rw [show 9 * (denseOutside G q).card * q^2 = D.card * (3*q)^2 by unfold D; ring]
  exact lo.trans (Nat.mul_le_mul_left (4^2)
    ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans h))

theorem dense_cost (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (hc : q ≤ (C G q).card) (small : (C G q).card ≤ 10^19*q)
    (hz : (R G q)ᶜ.card ≤ (C G q).card + 16 + (denseOutside G q).card) :
    (R G q)ᶜ.card ≤ 10^21*q ∧ (denseOutside G q).card ≤ 10^44 := by
  let Z := (R G q)ᶜ.card
  let D := (denseOutside G q).card
  have large : 512 ≤ q := le_trans (by norm_num : 512 ≤ (10:ℕ)^100) hq
  have pos : 0 < q := by omega
  have pos2 : 0 < q^2 := pow_pos pos _
  have half : 2*Z ≤ n := by
    apply le_of_mul_le_mul_right _ pos
    have support := support_complement G q hf hn cap
    unfold Z
    linarith only [support,Nat.mul_le_mul_left (R G q)ᶜ.card hc,Nat.zero_le (q*(C G q).card)]
  have budget : 160*(Z+q+1) ≤ 81*q^2 := by
    linarith only [half,hn,large,Nat.mul_le_mul_right q large]
  have square : 9*D*q^2 ≤ 16*(Z^2+(q+1)*Z) := dense_moment G q hf cap
  have absorbed : 10*D ≤ 9*Z := by
    apply le_of_mul_le_mul_right _ pos2
    linarith only [square,Nat.mul_le_mul_right Z budget]
  change Z ≤ (C G q).card + 16 + D at hz
  have linear : Z ≤ 10^21*q := by
    norm_num at small ⊢
    omega
  refine ⟨linear,?_⟩
  have product := Nat.mul_le_mul linear (show Z+q+1 ≤ (10^21+2)*q by
    norm_num at linear ⊢
    omega)
  change D ≤ 10^44
  apply le_of_mul_le_mul_right _ pos2
  linarith only [square,product,Nat.zero_le (q^2)]

#print axioms dense_moment
#print axioms dense_cost

end
end Erdos614.Odd.Plane
