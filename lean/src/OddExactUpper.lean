module
public import OddSmallExtended
public import OddSmallEquality
public import OddSmallEnd
public import OddSmallSizes
public import OddFirstProfile

/-!
# Exclusion of the second profile for large odd q
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem light_incl (hq : 10^100 ≤ q)
    (dj : ∀ x ∈ lightBlock G q, ∀ z ∈ lightBlock G q, x ≠ z →
      Disjoint (G.neighborSet x) (G.neighborSet z))
    (size : q ≤ (lightBlock G q).card + 10^36) :
    lightBlock G q ⊆ enlarged G q (lightBlock G q) := by
  intro x hx
  refine mem_filter.mpr ⟨(mem_filter.mp (light_one G q hx)).1,?_⟩
  have sub : (lightBlock G q).erase x ⊆ (lightBlock G q).filter (fun z => U G x z = 1) := by
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact mem_filter.mpr ⟨mem,light_miss_each G q dj hx mem ne.symm⟩
  have := card_le_card sub
  have := card_erase_add_one hx
  unfold missIn
  omega

theorem exclude_second {k : ℕ} {F : SimpleGraph (Fin (k^2+k))}
    (free : Sparse F 2) (odd : k%2=1) (hq : 10^100 ≤ k)
    (high : k*(k+1)^2 < 2*F.edgeFinset.card + 2*k)
    (large : k ≤ 100*(heavyOnes F k).card) : False := by
  have small : (completeRows F k).card ≤ 11*10^18*k := by
    by_contra! huge
    exact high.not_ge (large_rows_bound free odd (by omega) huge.le)
  have cap := odd_degree_cap F k free rfl odd (by omega) high
  have hw := (signed_budget F k free rfl high).2.1
  have near := (second_counts F k free rfl cap hw hq small large).2
  obtain ⟨sz,tm,ex,part⟩ := block_sizes F k free rfl cap hw hq small large
  let T := lightBlock F k
  let D := enlarged F k T
  have one : ∀ x ∈ T, delta F k x = 1 := fun _ h => (mem_filter.mp (light_one F k h)).2
  have dj := light_disjoint F k free rfl cap hq sz
  have upper : T.card ≤ k := (disjoint_lt odd hq free high dj).le
  have dd := enlarged_disjoint F k free rfl cap hw hq near one dj tm upper
  have less : D.card < k := disjoint_lt odd hq free high dd
  have incl : T ⊆ D := light_incl F k hq dj tm
  let E := leftover F k \ D
  let waste := fun w => T.filter fun z => U F w z = 1
  have thin : ∀ w ∈ E, (waste w).card ≤ 10^39 := by
    intro w wh
    obtain ⟨rem,out⟩ := mem_sdiff.mp wh
    have outside : w ∉ T := fun h => out (incl h)
    apply miss_small_strong F k free rfl cap hw hq near one dj tm upper outside
    exact lt_of_not_ge fun many => out (mem_filter.mpr ⟨(mem_sdiff.mp rem).1,many⟩)
  have cost : (E.biUnion waste).card ≤ 10^36 * 10^39 :=
    (card_biUnion_le_card_mul E waste _ thin).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ex))
  let A := T \ E.biUnion waste
  have sub : A ⊆ lightBlock F k := sdiff_subset
  have bound : T.card ≤ A.card + (E.biUnion waste).card := card_le_card_sdiff_add_card
  have plenty : 2 ≤ A.card := by change k ≤ T.card + _ at tm; omega
  have few : 2*(lightBlock F k \ A).card ≤ k := by
    have := card_sdiff_add_card_eq_card sub
    change k ≤ T.card + _ at tm
    unfold T at *
    omega
  have each (x) (hx : x ∈ A) :
      (highMiss F k x).Nonempty ∧ F.neighborFinset x ∩ lowSet F k ⊆ goodHeavy F k := by
    refine row_equality F k free rfl cap hq part dj incl less (sub hx) ?_
    intro w hw miss
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨w,hw,mem_filter.mpr ⟨sub hx,(U_symm F w x).trans miss⟩⟩)
  exact second_end F k free rfl cap odd hq sz part sub plenty few dj
    (fun x hx => (each x hx).1) (fun x hx => (each x hx).2)

/-- The upper bound for each individual graph, without any assumptions
on the degree distribution or the number of complete rows. -/
theorem graph_upper {k : ℕ} {F : SimpleGraph (Fin (k^2+k))}
    (free : Sparse F 2) (odd : k%2=1) (hq : 10^100 ≤ k) :
    2*F.edgeFinset.card + 2*k ≤ k*(k+1)^2 := by
  by_contra! high
  have few := exclude_first free odd hq high
  have small : (completeRows F k).card ≤ 11*10^18*k := by
    by_contra! huge
    exact high.not_ge (large_rows_bound free odd (by omega) huge.le)
  have cap := odd_degree_cap F k free rfl odd (by omega) high
  have hw := (signed_budget F k free rfl high).2.1
  have lower := profile_lower F k free rfl odd (by omega) high
  exact exclude_second free odd hq high (many_heavy F k free rfl cap hw hq small lower few.le)

/-- One below the plane order, in terms of Mathlib's extremal number. -/
theorem odd_upper (odd : q%2=1) (hq : 10^100 ≤ q) :
    SimpleGraph.extremalNumber (q^2+q) (SimpleGraph.cycleGraph 4) + q ≤ q*(q+1)^2/2 := by
  have h := (target_iff q).mpr fun _ free => graph_upper free odd hq
  unfold Target at h
  omega

#print axioms light_incl
#print axioms exclude_second
#print axioms graph_upper
#print axioms odd_upper
end
end Erdos614.Odd.Small
