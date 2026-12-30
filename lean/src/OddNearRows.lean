module

public import OddSingleMiss

/-!
# Missing mass outside single witnesses of deficiency-two vertices

In the near branch of Section 3, remove from the high rows every
single witness whose low neighbor has deficiency two.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def cleanTwo := univ.filter fun i => ∃ y, Witness.Single G q i y ∧ delta G q y = 2

/-- Each good row outside cleanTwo hits a low vertex outside S₂. -/
theorem good_le_clean_two (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} (low : S ⊆ lowSet G q) :
    (good G q S).card ≤ (cleanTwo G q).card +
      (lowSet G q \ (S.filter fun y => delta G q y = 2)).card * q := by
  let R := lowSet G q \ (S.filter fun y => delta G q y = 2)
  have cover : good G q S ⊆ cleanTwo G q ∪ R.biUnion (fun y => G.neighborFinset y) := by
    intro i hi
    obtain ⟨di,hs⟩ := (mem_filter.mp hi).2
    unfold hits at hs
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter (G.Adj i)).card by omega)
    obtain ⟨hyS,hiy⟩ := mem_filter.mp hy
    by_cases hp : i ∈ R.biUnion (fun y => G.neighborFinset y)
    · exact mem_union_right _ hp
    have all (z) (hz : z ∈ lowSet G q) (hiz : G.Adj i z) :
        z ∈ S ∧ delta G q z = 2 := by
      apply mem_filter.mp
      by_contra hm
      exact hp (mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨hz,hm⟩,
        (G.mem_neighborFinset z i).mpr hiz.symm⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _, y, ⟨di,hiy,?_⟩, (all y (low hyS) hiy).2⟩
    intro z hz
    have hle := cap z
    by_contra hne
    obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
    have hiz := (G.mem_neighborFinset i z).mp hz'
    have hzS := (all z ((mem_lowSet G q).mpr (by omega)) hiz).1
    exact hzy (card_le_one.mp hs.le z (mem_filter.mpr ⟨hzS,hiz⟩) y hy)
  have bound := card_biUnion_le_card_mul R (fun y => G.neighborFinset y) q
    (fun y hy => by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (mem_lowSet G q).mp (mem_sdiff.mp hy).1)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

/-- The sum of all high missing masses is at most q(q+1) under the
strict-failure budget. The degree cap suffices in the weighted sum. -/
theorem high_missing_mass (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2) :
    (∑ i ∈ (lowSet G q)ᶜ, u G i) ≤ (q:ℤ)*(q+1) := by
  have total : (∑ i ∈ (lowSet G q)ᶜ, (u G i + 1)) ≤ ((q:ℤ)+1)*W G q := by
    calc
      _ = ∑ i ∈ (lowSet G q)ᶜ, ∑ j ∈ G.neighborFinset i, delta G q j := by
        apply sum_congr rfl
        intro i hi
        have h : delta G q i = 0 := by
          have := outside_low G q cap hi
          unfold delta
          omega
        rw [row G q free (by simpa [pow_two] using hn), h, mul_zero]
        omega
      _ ≤ ∑ i, ∑ j ∈ G.neighborFinset i, delta G q j :=
        sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun j _ => delta_nonneg cap j
      _ ≤ _ := by
        rw [sum_neighbors, ← sum_delta G q, mul_sum]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast cap j) (delta_nonneg cap j)
  have ls : ((lowSet G q).card : ℤ) ≤ W G q := by
    have h := sum_le_sum (s := lowSet G q) (fun i hi => low_delta G q hi)
    rw [sum_low_delta G q cap] at h
    simpa using h
  have split : (lowSet G q).card + (lowSet G q)ᶜ.card = q^2+q := by simpa using hn
  have eq : ((lowSet G q).card : ℤ) + (lowSet G q)ᶜ.card = (q:ℤ)^2+q := by
    exact_mod_cast split
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at total
  linarith only [total, ls, eq, hw,
    mul_le_mul_of_nonneg_left hw (show (0:ℤ) ≤ q+1 by positivity)]

/-- The total cost of the high rows remaining after clean rows are removed. -/
theorem clean_two_mass (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {S : Finset (Fin n)} (low : S ⊆ lowSet G q) (size : q ≤ S.card) :
    (∑ i ∈ ((lowSet G q)ᶜ \ cleanTwo G q), u G i) ≤
      (∑ y ∈ S, B G q S y) +
      (q:ℤ) * ((lowSet G q \ (S.filter fun y => delta G q y = 2)).card : ℤ) := by
  have sub : cleanTwo G q ⊆ (lowSet G q)ᶜ := by
    intro i hi
    obtain ⟨y,hy,_⟩ := (mem_filter.mp hi).2
    simp [mem_lowSet, hy.full]
  have clean : (∑ i ∈ cleanTwo G q, u G i) = ((cleanTwo G q).card : ℤ) := by
    have h (i) (hi : i ∈ cleanTwo G q) : u G i = 1 := by
      obtain ⟨y,hy,dy⟩ := (mem_filter.mp hi).2
      rw [single_u free hn hy, dy]
      decide
    simp [sum_congr rfl h]
  have total := high_missing_mass G q free hn cap hw
  rw [← sum_sdiff sub (f := u G), clean] at total
  have rows : ((good G q S).card : ℤ) ≤ (cleanTwo G q).card +
      ((lowSet G q \ (S.filter fun y => delta G q y = 2)).card : ℤ) * q := by
    exact_mod_cast good_le_clean_two G q cap low
  rw [B_total]
  have hs : (q:ℤ) ≤ S.card := by exact_mod_cast size
  linarith only [total, rows, mul_le_mul_of_nonneg_right hs
    (show (0:ℤ) ≤ q+1 by positivity)]

#print axioms good_le_clean_two
#print axioms high_missing_mass
#print axioms clean_two_mass

end
end Erdos614.Odd.Cover
