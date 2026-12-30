module

public import OddSmallCoverage

/-!
# Light partners in the second profile

Each X-row through a deficiency-one vertex supplies a distinct second
endpoint. At a heavy vertex in the involution domain, all but a bounded
number of these endpoints are light.
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset
open Erdos614.Odd.Cover (highMiss Twin)
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def lights := (lowSet G q).filter fun w => (highMiss G q w).card ≤ 1

def partners (y : Fin n) := (lights G q ∩ ones G q).filter fun z =>
  ∃ i ∈ Xy G q y, G.Adj i z

/-- The second endpoints of distinct X-rows through y are distinct. -/
private theorem Xy_le_endpoints (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {y : Fin n} (hy : y ∈ ones G q)
    {T : Finset (Fin n)}
    (cover : ∀ i ∈ Xy G q y, ∀ z ∈ ones G q, Twin G q i y z → z ∈ T) :
    (Xy G q y).card ≤ T.card := by
  let : Inhabited (Fin n) := ⟨y⟩
  choose! f hf twin using fun i hi => twin_of_one G q free hn cap hy (i := i) hi
  apply card_le_card_of_injOn f
  · intro i hi
    exact cover i hi (f i) (hf i hi) (twin i hi)
  · intro i hi j hj eq
    have h := twin i hi
    rw [eq] at h
    exact h.row_eq free (twin j hj)

/-- A heavy second endpoint has just one incident X-row. -/
theorem partner_count (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 4 ≤ q) {B : ℕ} (small : (completeRows G q).card ≤ B*q)
    {y : Fin n} (hy : y ∈ heavyOnes G q) (many : q ≤ 2*(Xy G q y).card)
    (image : (Xy G q (commonMiss G q y)).Nonempty) :
    (Xy G q y).card ≤ (partners G q y).card + 8*B := by
  let D := (lowSet G q).filter fun z => (Xy G q z).card = 1
  have few : D.card ≤ 8*B := by
    refine few_half G q free hn cap hw small (filter_subset _ _) ?_
    intro z hz
    have := (mem_filter.mp hz).2
    omega
  obtain ⟨hy1,heavy⟩ := mem_filter.mp hy
  refine le_trans ?_ ((card_union_le (partners G q y) D).trans (Nat.add_le_add_left few _))
  apply Xy_le_endpoints G q free hn cap hy1
  intro i hi z hz twin
  have low := (mem_filter.mp hz).1
  by_cases light : (highMiss G q z).card ≤ 1
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨low,light⟩,hz⟩,i,hi,twin.right⟩)
  have iz : i ∈ Xy G q z := mem_filter.mpr ⟨(mem_filter.mp hi).1,twin.right.symm⟩
  have one := common_partner_one G q free cap heavy (by omega) image
    (show 2 ≤ (highMiss G q z).card by omega) twin.ne hi iz
  exact mem_union_right _ (mem_filter.mpr ⟨low,one⟩)

/-- The light second endpoints share a neighbor with the chosen vertex. -/
theorem heavy_lower (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {z : Fin n} (hz : z ∈ ones G q) :
    (Xy G q z).card ≤ (heavyOnes G q).card +
      ((lights G q).filter fun w => U G z w = 0).card := by
  refine le_trans ?_ (card_union_le _ _)
  apply Xy_le_endpoints G q free hn cap hz
  intro i _ w hw twin
  by_cases heavy : 2 ≤ (highMiss G q w).card
  · exact mem_union_left _ (mem_filter.mpr ⟨hw,heavy⟩)
  have light : w ∈ lights G q := mem_filter.mpr ⟨(mem_filter.mp hw).1,by omega⟩
  have zero := (U_zero_iff twin.ne).mpr ⟨i,twin.left.symm,twin.right.symm⟩
  exact mem_union_right _ (mem_filter.mpr ⟨light,zero⟩)

#print axioms partner_count
#print axioms heavy_lower

end
end Erdos614.Odd.Small
