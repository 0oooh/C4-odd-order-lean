module

public import OddSmallLightCost
public import OddSmallPartners
public import OddSmallTypical

/-!
# The second profile has almost 2q vertices of deficiency one

Take one typical heavy vertex. Its light partners are numerous, and
averaging the row deficit and the light-column cost over them produces
a partner with almost q heavy second endpoints.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem second_counts (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (small : (completeRows G q).card ≤ 11*10^18*q)
    (large : q ≤ 100*(heavyOnes G q).card) :
    q ≤ (heavyOnes G q).card + 10^28 ∧ 2*q ≤ (ones G q).card + 10^29 := by
  obtain ⟨y,hy,_,many,many',ry,rf,sy⟩ := typical_exists G q free hn cap hw hq small large
  have ample : 10^30 ≤ q := le_trans (by decide) hq
  have present : (Xy G q (commonMiss G q y)).Nonempty := card_pos.mp (by omega)
  let P := partners G q y
  have count : q ≤ P.card + 10^27 := by
    have lo := partner_count G q free hn cap hw (by omega) small hy many present
    unfold r at ry
    change q ≤ (partners G q y).card + 10^27
    norm_num at lo ry ⊢
    omega
  have sub : P ⊆ ones G q := (filter_subset _ _).trans inter_subset_right
  have low : P ⊆ lowSet G q := sub.trans (filter_subset _ _)
  have light (w) (hw : w ∈ lights G q) : (highMiss G q w).card ≤ 1 := (mem_filter.mp hw).2
  have thin (z) (hz : z ∈ P) : (highMiss G q z).card ≤ 1 :=
    light z (mem_inter.mp (mem_filter.mp hz).1).1
  have disj : Disjoint (heavyOnes G q) P := by
    refine disjoint_left.mpr fun z h hz => ?_
    have := thin z hz
    have := (mem_filter.mp h).2
    omega
  have total : (heavyOnes G q).card + P.card ≤ (ones G q).card := by
    rw [← card_union_of_disjoint disj]
    exact card_le_card (union_subset (filter_subset _ _) sub)
  have ne (z) (hz : z ∈ P) : z ≠ y := by
    rintro rfl
    exact disjoint_left.mp disj hy hz
  have share (z) (hz : z ∈ P) : ∃ i ∈ Xy G q y, G.Adj i z := (mem_filter.mp hz).2
  have miss : (lowMiss G q y).card ≤ 2*10^26 := by
    have := lowMiss_cost G q free hn cap hy (by omega) present
    omega
  let c := fun z => ((lights G q).filter fun w => U G z w = 0).card
  have sumc : (∑ z ∈ P, c z) ≤ (2*q)*(2*10^26) + 2*(2*q) := by
    have size := (coverage_costs G q free hn cap hw).2.1
    have bound : (lights G q).card ≤ 2*q := (card_filter_le _ _).trans size
    refine (light_cost G q free hn cap hy (filter_subset _ _) light sub ne share).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul ((card_le_card low).trans size) miss)
      (Nat.mul_le_mul_left _ bound)
  have sumr := sum_le_sum_of_subset_of_nonneg (f := r G q) low
    (fun _ hz _ => r_nonneg G q hz)
  have good : ∃ z ∈ P, r G q z + (c z:ℤ) ≤ 10^28 := by
    by_contra! bad
    have lower := sum_le_sum (s := P) (fun z hz => (bad z hz).le)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib] at lower
    have half : q ≤ 2*P.card := by omega
    zify at half ample small sumc
    linarith only [lower,half,ample,small,sumc,sumr,r_bound G q free hn cap hw]
  obtain ⟨z,hz,paid⟩ := good
  have cover : (Xy G q z).card ≤ (heavyOnes G q).card + c z :=
    heavy_lower G q free hn cap (sub hz)
  unfold r at paid
  constructor <;> omega

#print axioms second_counts
end Erdos614.Odd.Small
