module
public import OddFarMass
public import OddSupports

/-!
# Missing columns forced by a light set

All but a small exceptional set of high rows meet a complete row.
If these rows miss no vertex in T, their missing mass must be paid
by low vertices outside T. A disjoint set J of light columns then
forces a quantitative inequality.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem high_missing_lower (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) :
    ((q:ℤ)+1)*(lowSet G q).card - W G q - profileDL G q - (lowSet G q)ᶜ.card ≤
      ∑ i ∈ (lowSet G q)ᶜ, u G i := by
  have h (i) (hi : i ∈ (lowSet G q)ᶜ) : u G i = sigma G q i - 1 := by
    have dz : delta G q i = 0 := by rw [delta,outside_low G q cap hi]; omega
    rw [row G q free (by simpa [sq] using hn),dz,mul_zero,sigma]
    ring
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have sm : (∑ i ∈ lowSet G q, (G.degree i:ℤ)) ≤ ∑ i, sigma G q i := by
    unfold sigma
    rw [sum_neighbors]
    refine (sum_le_sum (fun i hi => show (G.degree i:ℤ) ≤ G.degree i * delta G q i from
      le_mul_of_one_le_right (Int.natCast_nonneg _) (low_delta G q hi))).trans ?_
    exact sum_le_univ_sum_of_nonneg fun i => mul_nonneg (Int.natCast_nonneg _) (delta_nonneg cap i)
  rw [← sum_add_sum_compl (lowSet G q)] at sm
  have ds := sum_low_delta G q cap
  simp only [delta, sum_sub_distrib, sum_const, nsmul_eq_mul] at ds
  unfold profileDL
  unfold sigma at sm ⊢
  linarith only [sm,ds]

theorem light_column (cap : ∀ i, G.degree i ≤ q+1) (i : Fin n)
    (light : (highMiss G q i).card ≤ 1) :
    (∑ j ∈ (lowSet G q)ᶜ, U G i j) ≤ 1 := by
  have e (j) (hj : j ∈ (lowSet G q)ᶜ) :
      U G i j ≤ if j ∈ highMiss G q i then (1:ℤ) else 0 := by
    split
    · simp only [U,Matrix.of_apply,Witness.miss]; omega
    · rename_i h
      have : U G i j = 0 := by
        by_contra he
        exact h (mem_filter.mpr ⟨mem_univ _,outside_low G q cap hj,he⟩)
      exact this.le
  refine (sum_le_sum e).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one,filter_mem_eq_inter]
  exact_mod_cast (card_le_card inter_subset_right).trans light

theorem low_remaining (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {D : Finset (Fin n)} (low : D ⊆ lowSet G q) :
    (∑ j ∈ lowSet G q \ D, u G j) ≤
      (q:ℤ)*(W G q-D.card)+profileDL G q := by
  have h (j) (_ : j ∈ lowSet G q \ D) : u G j ≤ (q:ℤ)*delta G q j + sigma G q j := by
    rw [row G q free (by simpa [sq] using hn),sigma]; omega
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg q)) ?_
  · have sd := sum_sdiff low (f := delta G q)
    rw [sum_low_delta G q cap] at sd
    have a := sum_le_sum (s := D) fun j hj => low_delta G q (low hj)
    rw [sum_const,nsmul_eq_mul,mul_one] at a
    omega
  · exact sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => sum_nonneg fun j _ => delta_nonneg cap j)

theorem full_uncovered (free : Sparse G 2) (hn : n = q^2+q) (hq : 0 < q)
    {m : ℕ} (many : m*q ≤ (completeRows G q).card) :
    (m+1)*(Plane.NC G q)ᶜ.card ≤ n := by
  have e := Plane.full_neighborhood G q free (completeRows G q)
    (fun _ hi => (mem_completeRows_iff.mp hi).1)
  have size : (Plane.NC G q).card + (Plane.NC G q)ᶜ.card = n := by simp
  change (q+1)^2 * (completeRows G q).card ≤ (Plane.NC G q).card *
    (q+(completeRows G q).card) at e
  apply le_of_mul_le_mul_right _ hq
  linarith only [e,congrArg (fun a => a*(q+(completeRows G q).card)) size,
    congrArg (fun a => a*(completeRows G q).card) hn,
    Nat.mul_le_mul_left (Plane.NC G q)ᶜ.card many, Nat.zero_le ((q+1)*(completeRows G q).card)]

theorem rectangle_rows (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {V J T : Finset (Fin n)}
    (high : V ⊆ (lowSet G q)ᶜ) (low : J ∪ T ⊆ lowSet G q)
    (light : ∀ i ∈ J, (highMiss G q i).card ≤ 1)
    (rect : ∀ v ∈ V, ∀ w ∈ T, U G v w = 0) :
    (∑ i ∈ V ∩ Plane.NC G q, u G i) ≤ J.card +
      (q:ℤ)*(W G q-(J ∪ T).card)+profileDL G q := by
  let D := lowSet G q \ (J ∪ T)
  let R := V ∩ Plane.NC G q
  have row_cost (i) (hi : i ∈ R) :
      u G i = (∑ j ∈ J, U G i j) + ∑ j ∈ D, U G i j := by
    obtain ⟨hv,hc⟩ := mem_inter.mp hi
    obtain ⟨c,hc,hci⟩ := mem_biUnion.mp hc
    obtain ⟨dc,uc⟩ := mem_completeRows_iff.mp hc
    rw [← sum_union (show Disjoint J D by
      exact disjoint_left.mpr fun j hj hd => (mem_sdiff.mp hd).2 (mem_union_left _ hj))]
    symm
    unfold u
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    by_cases hjT : j ∈ T
    · exact rect i hv j hjT
    have hhi : j ∈ (lowSet G q)ᶜ := by
      refine mem_compl.mpr fun hl => hj ?_
      by_cases hjJ : j ∈ J
      · exact mem_union_left _ hjJ
      exact mem_union_right _ (mem_sdiff.mpr ⟨hl, fun h => (mem_union.mp h).elim hjJ hjT⟩)
    exact zero_row_neighbor G q free uc
      (by rw [delta,delta,dc,outside_low G q cap hhi]) ((G.mem_neighborFinset c i).mp hci)
  have charge (i : Fin n) : (∑ j ∈ R, U G j i) = ∑ j ∈ R, U G i j :=
    sum_congr rfl fun _ _ => U_symm G _ _
  have s1 : (∑ j ∈ J, ∑ i ∈ R, U G i j) ≤ (J.card:ℤ) := by
    have h (j) (hj : j ∈ J) : (∑ i ∈ R, U G i j) ≤ 1 := by
      rw [charge]
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (show R ⊆ (lowSet G q)ᶜ from inter_subset_left.trans high)
        (fun i _ _ => U_nonneg G _ _)) (light_column G q cap j (light j hj))
    simpa using sum_le_sum h
  have s2 : (∑ j ∈ D, ∑ i ∈ R, U G i j) ≤ ∑ j ∈ D, u G j := by
    refine sum_le_sum fun j _ => ?_
    rw [charge]
    exact sum_le_univ_sum_of_nonneg fun _ => U_nonneg G _ _
  have flip (Q : Finset (Fin n)) : (∑ i ∈ R, ∑ j ∈ Q, U G i j) =
      ∑ j ∈ Q, ∑ i ∈ R, U G i j := sum_comm (f := fun i j => U G i j)
  rw [sum_congr rfl row_cost, sum_add_distrib, flip, flip D]
  rw [add_assoc]
  exact add_le_add s1 (s2.trans (low_remaining G q free hn cap low))

theorem rectangle_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    {V J T : Finset (Fin n)}
    (high : V ⊆ (lowSet G q)ᶜ) (low : J ∪ T ⊆ lowSet G q)
    (disj : Disjoint J T)
    (light : ∀ i ∈ J, (highMiss G q i).card ≤ 1)
    (rect : ∀ v ∈ V, ∀ w ∈ T, U G v w = 0)
    {r : ℕ} (few : (lowSet G q).card ≤ r^2)
    (room : ((lowSet G q)ᶜ \ (V ∩ Plane.NC G q)).card ≤ r^2) :
    ((q:ℤ)-1)*J.card ≤ (q:ℤ)*(q-(T.card:ℤ)) + (4*(q:ℤ)+2)*(2*(q:ℤ)-(lowSet G q).card)
      + 6*(q:ℤ)*r + 5*q := by
  have lo := high_missing_lower G q free hn cap
  have hi := rectangle_rows G q free hn cap high low light rect
  rw [card_union_of_disjoint disj, Nat.cast_add] at hi
  have outside := far_mass G q free hn cap hw _ sdiff_subset room
  have sub : V ∩ Plane.NC G q ⊆ (lowSet G q)ᶜ := inter_subset_left.trans high
  rw [← sum_sdiff sub] at lo
  have internal := far_internal G q free cap hw few
  have excess := far_excess G q cap hw (lowSet G q)
  rw [sum_sub_distrib] at excess
  have dl : profileDL G q ≤ 2*(q:ℤ)+2*(q:ℤ)*r + q*(2*(q:ℤ)-(lowSet G q).card) := by
    change (∑ i ∈ lowSet G q, sigma G q i) ≤ _
    linarith only [internal,excess]
  have cs : (lowSet G q).card + (lowSet G q)ᶜ.card = q^2+q := by simpa using hn
  zify at cs
  have q0 := Int.natCast_nonneg q
  linarith only [lo,hi,outside,dl,cs,hw,mul_le_mul_of_nonneg_left hw q0,q0]

#print axioms high_missing_lower
#print axioms light_column
#print axioms low_remaining
#print axioms full_uncovered
#print axioms rectangle_rows
#print axioms rectangle_cost
end Erdos614.Odd.Cover
