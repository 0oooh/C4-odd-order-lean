module
public import OddSmallBlock
public import OddSmallSecond

/-!
# The two sets used to exclude the second profile
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset
open Erdos614.Odd.Cover (highMiss Twin)
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def mates (x : Fin n) := (goodHeavy G q).filter fun y => x ∈ partners G q y
def lightBlock := (lights G q ∩ ones G q).filter fun x => 7*q ≤ 10*(mates G q x).card
def leftover := lowSet G q \ (goodHeavy G q ∪ lightBlock G q)

theorem heavy_one {y} (hy : y ∈ goodHeavy G q) : y ∈ ones G q :=
  (mem_filter.mp (mem_filter.mp hy).1).1

theorem light_one {x} (hx : x ∈ lightBlock G q) : x ∈ ones G q :=
  (mem_inter.mp (mem_filter.mp hx).1).2

theorem light_miss {x} (hx : x ∈ lightBlock G q) : (highMiss G q x).card ≤ 1 :=
  (mem_filter.mp (mem_inter.mp (mem_filter.mp hx).1).1).2

theorem blocks_disjoint : Disjoint (goodHeavy G q) (lightBlock G q) := by
  refine disjoint_left.mpr fun y hy h => ?_
  have := light_miss G q h
  have := (mem_filter.mp (mem_filter.mp hy).1).2
  omega

theorem mate_twin (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {x y : Fin n} (hy : y ∈ mates G q x) :
    ∃ i ∈ Xy G q y, Twin G q i y x := by
  obtain ⟨hb,hp⟩ := mem_filter.mp hy
  obtain ⟨⟨xl,x1⟩,i,hi,ix⟩ := (show
      (x ∈ lights G q ∧ x ∈ ones G q) ∧ ∃ i ∈ Xy G q y, G.Adj i x from by
      simpa only [partners,mem_filter,mem_inter] using hp)
  obtain ⟨z,_,twin⟩ := twin_of_one G q free hn cap (heavy_one G q hb) hi
  have ne : x ≠ y := by
    have := (mem_filter.mp xl).2
    have := (mem_filter.mp (mem_filter.mp hb).1).2
    rintro rfl
    omega
  have eq : x = z := by
    by_contra hh
    have := twin.rest x ix ne hh
    have := (mem_lowSet G q).mp (mem_filter.mp x1).1
    omega
  exact ⟨i,hi,eq.symm ▸ twin⟩

#print axioms heavy_one
#print axioms light_one
#print axioms light_miss
#print axioms blocks_disjoint
#print axioms mate_twin
end
end Erdos614.Odd.Small
