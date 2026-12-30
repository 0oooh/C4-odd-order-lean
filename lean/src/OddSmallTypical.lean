module

public import OddBadImage
public import OddSmallDensity

/-!
# Typical heavy vertices of deficiency one

Discard the vertices with few incident X-rows, a high image, or a low
image with few incident X-rows. On the remaining set the common-miss
map is injective. The two row deficits and the neighborhood deficiency
can then be averaged together.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Preimages of the low vertices with too few X-neighbors. -/
theorem bad_low_image (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    {Y : Finset (Fin n)} (low : Y ⊆ lowSet G q)
    (many : ∀ y ∈ Y, q ≤ 2*(Xy G q y).card)
    (heavy : ∀ y ∈ Y, 2 ≤ (highMiss G q y).card)
    (image : ∀ y ∈ Y, commonMiss G q y ∈ lowSet G q)
    (few : ∀ y ∈ Y, 2*(Xy G q (commonMiss G q y)).card ≤ q) :
    1000*Y.card ≤ q := by
  let Z := Y.image (commonMiss G q)
  have sub : Z ⊆ lowSet G q := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact image y hy
  have thin (v) (hv : v ∈ Z) : 2*(Xy G q v).card ≤ q := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact few y hy
  have cnt := few_half G q free hn cap hw small sub thin
  have mass := sum_le_sum (s := Z) fun i _ => small_u G q free hn cap hw hq small i
  rw [← mul_sum,sum_const,nsmul_eq_mul] at mass
  have hit : ∀ y ∈ Y, commonMiss G q y ∈ Z := fun _ hy => mem_image_of_mem _ hy
  have cost := image_cost G q free hn cap low heavy hit
  have lower := sum_le_sum (s := Y) (fun y hy =>
    show (q:ℤ) ≤ 2*((Xy G q y).card:ℤ) by exact_mod_cast many y hy)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at lower
  apply le_of_mul_le_mul_right _ (show 0 < q from lt_of_lt_of_le (by norm_num) hq)
  zify at cnt ⊢
  linarith only [lower,cost,mass,mul_le_mul_of_nonneg_right cnt (sq_nonneg (q:ℤ)),
    sq_nonneg (q:ℤ)]

/-- Eligibility for the common-miss involution and the two half-size tests. -/
def RegularOne (y : Fin n) : Prop :=
  y ∈ heavyOnes G q ∧ commonMiss G q y ∈ lowSet G q ∧
    q ≤ 2*(Xy G q y).card ∧ q ≤ 2*(Xy G q (commonMiss G q y)).card

theorem typical_set (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (large : q ≤ 100*(heavyOnes G q).card) :
    ∃ Y : Finset (Fin n), q ≤ 200*Y.card ∧ ∀ y ∈ Y, RegularOne G q y := by
  let A := (heavyOnes G q).filter fun y => q ≤ 2*(Xy G q y).card
  let D := A.filter fun y => commonMiss G q y ∈ lowSet G q
  let Y := D.filter fun y => q ≤ 2*(Xy G q (commonMiss G q y)).card
  have sub : heavyOnes G q ⊆ lowSet G q := (filter_subset _ _).trans (filter_subset _ _)
  have ample : 10^30 ≤ q := le_trans (by decide) hq
  have first : (heavyOnes G q).card ≤ A.card + 8*(11*10^18) := by
    let U := (heavyOnes G q).filter fun y => ¬ q ≤ 2*(Xy G q y).card
    have bound : U.card ≤ 8*(11*10^18) :=
      few_half G q free hn cap hw small ((filter_subset _ _).trans sub)
        (fun _ hy => le_of_not_ge (mem_filter.mp hy).2)
    have split : A.card + U.card = (heavyOnes G q).card :=
      card_filter_add_card_filter_not (fun y => q ≤ 2*(Xy G q y).card)
    exact split.symm.le.trans (Nat.add_le_add_left bound _)
  have low : A ⊆ lowSet G q := (filter_subset _ _).trans sub
  have many (y) (hy : y ∈ A) : q ≤ 2*(Xy G q y).card := (mem_filter.mp hy).2
  have heavy (y) (hy : y ∈ A) : 2 ≤ (highMiss G q y).card :=
    (mem_filter.mp (mem_filter.mp hy).1).2
  have second : A.card ≤ D.card + 8*(11*10^18) := by
    let U := A.filter fun y => commonMiss G q y ∉ lowSet G q
    have bound : U.card ≤ 8*(11*10^18) :=
      bad_image G q free hn cap hw (le_trans (by decide) ample) small
        ((filter_subset _ _).trans low)
        (fun y hy => many y (mem_filter.mp hy).1)
        (fun y hy => heavy y (mem_filter.mp hy).1)
        (fun _ hy => (mem_filter.mp hy).2)
    have split : D.card + U.card = A.card :=
      card_filter_add_card_filter_not (fun y => commonMiss G q y ∈ lowSet G q)
    exact split.symm.le.trans (Nat.add_le_add_left bound _)
  have third : 1000*D.card ≤ 1000*Y.card + q := by
    let U := D.filter fun y => ¬ q ≤ 2*(Xy G q (commonMiss G q y)).card
    have subU : U ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have bound : 1000*U.card ≤ q :=
      bad_low_image G q free hn cap hw hq small (subU.trans low)
        (fun y hy => many y (subU hy))
        (fun y hy => heavy y (subU hy))
        (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2)
        (fun _ hy => le_of_not_ge (mem_filter.mp hy).2)
    have split : Y.card + U.card = D.card :=
      card_filter_add_card_filter_not (fun y => q ≤ 2*(Xy G q (commonMiss G q y)).card)
    omega
  refine ⟨Y,?_,?_⟩
  · norm_num at first second ample
    omega
  intro y hy
  obtain ⟨hd,last⟩ := mem_filter.mp hy
  obtain ⟨ha,lowimage⟩ := mem_filter.mp hd
  exact ⟨(mem_filter.mp ha).1,lowimage,many y ha,last⟩

/-- The row deficit of each image is charged once thanks to injectivity. -/
theorem typical_cost (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2) (hq : 4 ≤ q)
    {Y : Finset (Fin n)} (reg : ∀ y ∈ Y, RegularOne G q y) :
    (∑ y ∈ Y, (r G q y + r G q (commonMiss G q y) + sigma G q y)) ≤
      9*((completeRows G q).card:ℤ) := by
  have sub : Y ⊆ lowSet G q := by
    intro y hy
    exact (mem_filter.mp (mem_filter.mp (reg y hy).1).1).1
  have image : Y.image (commonMiss G q) ⊆ lowSet G q := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (reg y hy).2.1
  have inj : Set.InjOn (commonMiss G q) (Y : Set (Fin n)) := by
    apply common_injOn G q free cap
    intro y hy
    obtain ⟨heavy,_,a,b⟩ := reg y hy
    exact ⟨(mem_filter.mp heavy).2,by omega,card_pos.mp (by omega)⟩
  have charge (S : Finset (Fin n)) (low : S ⊆ lowSet G q) :
      (∑ y ∈ S, r G q y) ≤ 4*((completeRows G q).card:ℤ) := by
    have h := sum_le_sum_of_subset_of_nonneg (f := r G q) low
      (fun _ hy _ => r_nonneg G q hy)
    have bound := r_bound G q free hn cap hw
    omega
  have left := charge Y sub
  have right := charge _ image
  rw [sum_image inj] at right
  have weight : (∑ y ∈ Y, sigma G q y) ≤ profileDL G q :=
    sum_le_sum_of_subset_of_nonneg (f := sigma G q) sub
      (fun _ _ _ => sum_nonneg fun z _ => delta_nonneg cap z)
  have eq := profile_identity G q free hn cap
  obtain ⟨s,r₀,_,e⟩ := profile_costs G q cap
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [eq,left,right,weight,s,r₀,e,mul_le_mul_of_nonneg_left hw
    (show (0:ℤ) ≤ q+2 by positivity)]

/-- A heavy endpoint with small deficits on both sides and small
neighborhood weight. -/
theorem typical_exists (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (large : q ≤ 100*(heavyOnes G q).card) :
    ∃ y ∈ heavyOnes G q, commonMiss G q y ∈ lowSet G q ∧
      q ≤ 2*(Xy G q y).card ∧ q ≤ 2*(Xy G q (commonMiss G q y)).card ∧
      r G q y ≤ 10^26 ∧ r G q (commonMiss G q y) ≤ 10^26 ∧ sigma G q y ≤ 10^26 := by
  obtain ⟨Y,size,reg⟩ := typical_set G q free hn cap hw hq small large
  have pos : 4 ≤ q := le_trans (by decide) hq
  have cost := typical_cost G q free hn cap hw pos reg
  let price := fun y => r G q y + r G q (commonMiss G q y) + sigma G q y
  have found : ∃ y ∈ Y, price y ≤ 10^26 := by
    by_contra! bad
    have lower := sum_le_sum (s := Y) (fun i hi => (bad i hi).le)
    rw [sum_const,nsmul_eq_mul] at lower
    have bound := lower.trans cost
    zify at pos small size
    linarith only [pos,size,small,bound]
  obtain ⟨y,hy,paid⟩ := found
  obtain ⟨heavy,image,a,b⟩ := reg y hy
  have left := r_nonneg G q (mem_filter.mp (mem_filter.mp heavy).1).1
  have right := r_nonneg G q image
  have weight : 0 ≤ sigma G q y := sum_nonneg fun z _ => delta_nonneg cap z
  unfold price at paid
  exact ⟨y,heavy,image,a,b,by omega,by omega,by omega⟩

#print axioms bad_low_image
#print axioms typical_set
#print axioms typical_cost
#print axioms typical_exists
end Erdos614.Odd.Small
