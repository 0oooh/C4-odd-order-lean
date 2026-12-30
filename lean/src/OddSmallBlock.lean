module

public import OddSmallTypical
public import OddSmallPartners

/-!
# A large involution block of heavy vertices

With almost 2q vertices of deficiency one, the *total* excess
deficiency on the low vertices is bounded. Charge it only once
when estimating the missing mass of discarded low images.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset
open Erdos614.Odd.Cover (highMiss sigma)
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

noncomputable def goodHeavy := (heavyOnes G q).filter fun y =>
  commonMiss G q y ∈ heavyOnes G q ∧ 3*q ≤ 4*(Xy G q y).card ∧
    3*q ≤ 4*(Xy G q (commonMiss G q y)).card

theorem block_involution (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 4 ≤ q) {y : Fin n} (hy : y ∈ goodHeavy G q) :
    commonMiss G q y ∈ goodHeavy G q ∧ commonMiss G q (commonMiss G q y) = y := by
  obtain ⟨heavy,hf,a,b⟩ := mem_filter.mp hy
  have inv := (common_involution G q free cap (mem_filter.mp heavy).2
    (by omega) (card_pos.mp (by omega))).2
  exact ⟨mem_filter.mpr ⟨hf,by rw [inv]; exact ⟨heavy,b,a⟩⟩,inv⟩

theorem block_partners (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 4 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    {y : Fin n} (hy : y ∈ goodHeavy G q) :
    (Xy G q y).card ≤ (partners G q y).card + 8*(11*10^18) := by
  obtain ⟨heavy,_,a,b⟩ := mem_filter.mp hy
  exact partner_count G q free hn cap hw hq small heavy (by omega) (card_pos.mp (by omega))

theorem block_partners_many (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    {y : Fin n} (hy : y ∈ goodHeavy G q) :
    7*q ≤ 10*(partners G q y).card := by
  have big : 10^30 ≤ q := le_trans (by decide) hq
  have count := block_partners G q free hn cap hw (le_trans (by decide) hq) small hy
  have := (mem_filter.mp hy).2.2.1
  norm_num at big count
  omega

/-- A quarter of the row deficit per vertex is enough to control
the vertices failing the stronger size requirement. -/
theorem few_quarter (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    {D : Finset (Fin n)} (low : D ⊆ lowSet G q)
    (few : ∀ y ∈ D, 4*(Xy G q y).card ≤ 3*q) : D.card ≤ 16*B := by
  have base := r_bound G q free hn cap hw
  have step (y) (hy : y ∈ D) : (q:ℤ) ≤ 4*r G q y := by
    have := few y hy
    unfold r
    omega
  have paid := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum] at paid
  have total := sum_le_sum_of_subset_of_nonneg (f := r G q) low
    (fun _ hy _ => r_nonneg G q hy)
  have strict : (D.card:ℤ)*q < 16*((completeRows G q).card : ℤ) := by omega
  have lt : D.card*q < 16*(completeRows G q).card := by exact_mod_cast strict
  have top := lt.trans_le (Nat.mul_le_mul_left 16 small)
  rw [← mul_assoc] at top
  exact (lt_of_mul_lt_mul_right top (Nat.zero_le q)).le

/-- A uniform bound for the missing mass of any subset of L. -/
theorem block_mass (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (near : 2*q ≤ (ones G q).card+10^29)
    {Z : Finset (Fin n)} (sub : Z ⊆ lowSet G q) :
    (∑ v ∈ Z, u G v) ≤ (3*(Z.card:ℤ)+10^29)*q := by
  have count : (ones G q).card ≤ (lowSet G q).card := card_le_card (filter_subset _ _)
  have excess : (∑ v ∈ Z, (delta G q v-1)) ≤ profileS G q :=
    sum_le_sum_of_subset_of_nonneg sub fun _ hv _ => sub_nonneg.mpr (low_delta G q hv)
  rw [profileS_eq G q cap,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at excess
  have mass : (∑ v ∈ Z, delta G q v) ≤ (Z.card:ℤ)+10^29 := by
    norm_num at near ⊢
    omega
  have each (v : Fin n) (_hv : v ∈ Z) :
      u G v ≤ (q:ℤ)*delta G q v + 2*q := by
    rw [row G q free (by simpa [pow_two] using hn)]
    have weight : (∑ i ∈ G.neighborFinset v, delta G q i) ≤ W G q := by
      rw [← sum_delta]
      exact sum_le_univ_sum_of_nonneg fun i => delta_nonneg cap i
    omega
  have total := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  linarith only [total,mul_le_mul_of_nonneg_left mass (Int.natCast_nonneg q)]

private theorem block_low_loss (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 4 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (near : 2*q ≤ (ones G q).card+10^29)
    {Y : Finset (Fin n)} (hy : Y ⊆ heavyOnes G q)
    (many : ∀ y ∈ Y, 3*q ≤ 4*(Xy G q y).card)
    (image : ∀ y ∈ Y, commonMiss G q y ∈ lowSet G q)
    (bad : ∀ y ∈ Y, y ∉ goodHeavy G q) :
    Y.card ≤ 10^31 := by
  let Z := Y.image (commonMiss G q)
  have sub : Z ⊆ lowSet G q := by
    intro v hv
    obtain ⟨y,hyY,rfl⟩ := mem_image.mp hv
    exact image y hyY
  have heavy (y) (hyY : y ∈ Y) : 2 ≤ (highMiss G q y).card := (mem_filter.mp (hy hyY)).2
  have thin (v) (hv : v ∈ Z ∩ ones G q) : 4*(Xy G q v).card ≤ 3*q := by
    obtain ⟨hz,one⟩ := mem_inter.mp hv
    obtain ⟨y,hyY,rfl⟩ := mem_image.mp hz
    have xy := many y hyY
    have miss := card_le_card (Xy_subset G q free cap (heavy y hyY))
    have fheavy : commonMiss G q y ∈ heavyOnes G q :=
      mem_filter.mpr ⟨one,by omega⟩
    by_contra! big
    exact bad y hyY (mem_filter.mpr ⟨hy hyY,fheavy,xy,big.le⟩)
  have few := few_quarter G q free hn cap hw small
    (inter_subset_left.trans sub) thin
  have cnt : Z.card ≤ 2*10^29 := by
    have union := card_union_add_card_inter Z (ones G q)
    have size := (card_le_card (union_subset sub (show ones G q ⊆ lowSet G q from
        filter_subset _ _))).trans (coverage_costs G q free hn cap hw).2.1
    norm_num at near few ⊢
    omega
  have mass := block_mass G q free hn cap hw near sub
  have low : Y ⊆ lowSet G q := hy.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hit : ∀ y ∈ Y, commonMiss G q y ∈ Z := fun _ h => mem_image_of_mem _ h
  have cost := image_cost G q free hn cap low heavy hit
  have lower := sum_le_sum (s := Y) (fun y h =>
    show 3*(q:ℤ) ≤ 4*((Xy G q y).card:ℤ) by exact_mod_cast many y h)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at lower
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  zify at cnt ⊢
  linarith only [lower,cost,mass,mul_le_mul_of_nonneg_right cnt (Int.natCast_nonneg q),
    Int.natCast_nonneg q]

/-- All but a bounded number of heavy vertices lie in the block. -/
theorem block_count (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (big : q ≤ (heavyOnes G q).card+10^28)
    (near : 2*q ≤ (ones G q).card+10^29) :
    q ≤ (goodHeavy G q).card+10^33 := by
  let A := (heavyOnes G q).filter fun y => 3*q ≤ 4*(Xy G q y).card
  let D := A.filter fun y => commonMiss G q y ∈ lowSet G q
  have h4 : 4 ≤ q := le_trans (by decide) hq
  have sub : heavyOnes G q ⊆ lowSet G q := (filter_subset _ _).trans (filter_subset _ _)
  have first : (heavyOnes G q).card ≤ A.card + 16*(11*10^18) := by
    let U := (heavyOnes G q).filter fun y => ¬ 3*q ≤ 4*(Xy G q y).card
    have bound : U.card ≤ 16*(11*10^18) :=
      few_quarter G q free hn cap hw small ((filter_subset _ _).trans sub)
        (fun _ h => le_of_not_ge (mem_filter.mp h).2)
    have split : A.card + U.card = (heavyOnes G q).card :=
      card_filter_add_card_filter_not (fun y => 3*q ≤ 4*(Xy G q y).card)
    exact split.symm.le.trans (Nat.add_le_add_left bound _)
  have low : A ⊆ lowSet G q := (filter_subset _ _).trans sub
  have many (y) (hy : y ∈ A) : 3*q ≤ 4*(Xy G q y).card := (mem_filter.mp hy).2
  have heavy (y) (hy : y ∈ A) : 2 ≤ (highMiss G q y).card :=
    (mem_filter.mp (mem_filter.mp hy).1).2
  have second : A.card ≤ D.card + 8*(11*10^18) := by
    let U := A.filter fun y => commonMiss G q y ∉ lowSet G q
    have bound : U.card ≤ 8*(11*10^18) :=
      bad_image G q free hn cap hw h4 small ((filter_subset _ _).trans low)
        (fun y hy => by have := many y (mem_filter.mp hy).1; omega)
        (fun y hy => heavy y (mem_filter.mp hy).1)
        (fun _ hy => (mem_filter.mp hy).2)
    have split : D.card + U.card = A.card :=
      card_filter_add_card_filter_not (fun y => commonMiss G q y ∈ lowSet G q)
    exact split.symm.le.trans (Nat.add_le_add_left bound _)
  have third : (D \ goodHeavy G q).card ≤ 10^31 := by
    have subA : D \ goodHeavy G q ⊆ A := sdiff_subset.trans (filter_subset _ _)
    exact block_low_loss G q free hn cap hw h4 small near (subA.trans (filter_subset _ _))
      (fun y hy => many y (subA hy))
      (fun _ hy => (mem_filter.mp (mem_sdiff.mp hy).1).2)
      (fun _ hy => (mem_sdiff.mp hy).2)
  have total : D.card ≤ (D \ goodHeavy G q).card + (goodHeavy G q).card :=
    card_le_card_sdiff_add_card
  norm_num at big first second third ⊢
  omega

#print axioms block_involution
#print axioms block_partners
#print axioms block_partners_many
#print axioms few_quarter
#print axioms block_mass
#print axioms block_count
end Erdos614.Odd.Small
