module
public import OddFirstCore
public import OddFirstOutside
public import OddBadImage
public import OddPlaneBound

/-!
# Ruling out the first profile

Every rich low column not missed by an outsider would have at least
q+1 high misses. Its common missed vertex must therefore be high.
There are few such columns, and too few outsiders to spoil all the others.
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem few_not_rich (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {b : ℕ} (small : (completeRows G q).card ≤ b*q) :
    (lowSet G q \ rich G q).card ≤ (ones G q).card + 8*b := by
  let S := lowSet G q \ rich G q
  have sub : S \ ones G q ⊆ lowSet G q := sdiff_subset.trans sdiff_subset
  have few : ∀ y ∈ S \ ones G q, 2*(Xy G q y).card ≤ q := by
    intro y hy
    have hl := sub hy
    obtain ⟨hs,no⟩ := mem_sdiff.mp hy
    by_contra! large
    have := Xy_delta_le G q free hn cap (card_pos.mp (by omega : 0 < (Xy G q y).card))
    have := low_delta G q hl
    have hne : delta G q y ≠ 1 := fun h => no (mem_filter.mpr ⟨hl,h⟩)
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,large.le⟩)
  have := few_half G q free hn cap hw small sub few
  have : S.card ≤ (S \ ones G q).card + (ones G q).card := card_le_card_sdiff_add_card
  change S.card ≤ _
  omega

theorem rich_high_misses (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {D : Finset (Fin n)} (less : D.card < q)
    {y : Fin n} (hy : y ∈ twos G q) (mem : y ∈ D)
    (outside : ∀ x ∈ lowSet G q \ D, U G x y ≠ 1) :
    q < (highMiss G q y).card := by
  have split : u G y ≤ ((D.erase y).card:ℤ) + (highMiss G q y).card := by
    have pt (j : Fin n) :
        U G y j ≤ (if j ∈ D.erase y then (1:ℤ) else 0) +
          (if j ∈ highMiss G q y then (1:ℤ) else 0) := by
      have val : U G y j = 0 ∨ U G y j = 1 := by
        simp only [U, Matrix.of_apply,Witness.miss]; omega
      rcases val with h|h
      · split <;> split <;> omega
      have ne : j ≠ y := by rintro rfl; simp at h
      by_cases low : j ∈ lowSet G q
      · have jd : j ∈ D := by
          by_contra out
          exact outside j (mem_sdiff.mpr ⟨low,out⟩) ((U_symm G j y).trans h)
        rw [ite_eq_left (mem_erase.mpr ⟨ne,jd⟩)]
        split <;> omega
      have hm : j ∈ highMiss G q y := mem_filter.mpr
        ⟨mem_univ _,outside_low G q cap (mem_compl.mpr low),by omega⟩
      rw [ite_eq_left hm]
      split <;> omega
    have total := sum_le_sum (s := univ) (fun j _ => pt j)
    rw [sum_add_distrib] at total
    simpa only [u,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] using total
  have eq := row G q free (by simpa [pow_two] using hn) y
  rw [(mem_filter.mp hy).2] at eq
  have pos : 0 ≤ ∑ j ∈ G.neighborFinset y, delta G q j :=
    sum_nonneg fun j _ => delta_nonneg cap j
  have := card_erase_add_one mem
  omega

theorem rich_bound (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    {m b : ℕ} (small : (completeRows G q).card ≤ b*q)
    (hq : 4 ≤ q) (room : 2*m ≤ q) (mp : 0 < m)
    (hd : ∀ x, delta G q x ≤ (m:ℤ)) (less : (core G q m).card < q) :
    (rich G q).card ≤ 8*b + (lowSet G q \ core G q m).card *
      (2*m+2*(lowSet G q \ core G q m).card+2) := by
  let F := lowSet G q \ core G q m
  let holes := fun x => (core G q m).filter fun y => U G x y = 1
  let Y := rich G q \ F.biUnion holes
  have sub := rich_core G q free hn cap room
  have rd (y) (hy : y ∈ Y) : y ∈ rich G q := (mem_sdiff.mp hy).1
  have many (y) (hy : y ∈ Y) : q ≤ 2*(Xy G q y).card := (mem_filter.mp (rd y hy)).2
  have low : Y ⊆ lowSet G q := fun _ h => ((mem_core G q).mp (sub (rd _ h))).1
  have large (y) (hy : y ∈ Y) : q < (highMiss G q y).card := by
    have corey := sub (rd y hy)
    refine rich_high_misses G q free hn cap less (mem_filter.mp (rd y hy)).1 corey ?_
    intro x hx h
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨corey,h⟩⟩)
  have heavy (y) (hy : y ∈ Y) : 2 ≤ (highMiss G q y).card := by have := large y hy; omega
  have high (y) (hy : y ∈ Y) : commonMiss G q y ∉ lowSet G q := by
    intro h
    have : (Xy G q y).Nonempty := card_pos.mp (by have := many y hy; omega)
    exact (large y hy).not_ge (Xy_high_le G q free cap (heavy y hy) this h)
  have first := bad_image G q free hn cap hw hq small low many heavy high
  have dj := core_disjoint G q free hn mp hd
  have rest := card_biUnion_le_card_mul F holes (2*m+2*F.card+2)
    (fun _ hx => outside_miss G q free cap m hd dj less.le hx)
  have le : (rich G q).card ≤ Y.card+(F.biUnion holes).card := card_le_card_sdiff_add_card
  exact le.trans (Nat.add_le_add first rest)

/-- A strict violation at one deletion cannot have 2q/3 or more
vertices of deficiency two. -/
theorem exclude_first {k : ℕ} {F : SimpleGraph (Fin (k^2+k))}
    (free : Sparse F 2) (odd : k%2 = 1) (hq : 10^100 ≤ k)
    (high : k*(k+1)^2 < 2*F.edgeFinset.card + 2*k) :
    3*(twos F k).card < 2*k := by
  by_contra! many
  have small : (completeRows F k).card ≤ 11*10^18*k := by
    by_contra! huge
    exact high.not_ge (large_rows_bound free odd (by omega) huge.le)
  have cap := odd_degree_cap F k free rfl odd (by omega) high
  have hw := (signed_budget F k free rfl high).2.1
  have hl := (low_range free odd (by omega) high).1
  have onesFew := first_ones F k free rfl cap hw small many
  have hd (x) : delta F k x ≤ (10:ℤ)^21 := by
    have := first_delta F k cap hw hl x
    omega
  have hd' : ∀ x, delta F k x ≤ ((10^21:ℕ):ℤ) := by exact_mod_cast hd
  have disj := core_disjoint F k free rfl (by decide : 0 < (10:ℕ)^21) hd'
  have less := disjoint_lt odd hq free high disj
  have cost := rich_bound F k free rfl cap hw small (by omega) (by omega) (by decide) hd' less
  have out := few_not_rich F k free rfl cap hw small
  have notrich : (lowSet F k).card ≤ (lowSet F k \ rich F k).card + (rich F k).card :=
    card_le_card_sdiff_add_card
  have few : (lowSet F k \ core F k (10^21)).card ≤ 10^21 := by
    have sub := rich_core F k free rfl cap (by omega : 2*10^21 ≤ k)
    have := card_le_card (sdiff_subset_sdiff (Subset.refl (lowSet F k)) sub)
    omega
  have cb := cost.trans (Nat.add_le_add_left (Nat.mul_le_mul few
    (show 2*10^21+2*(lowSet F k \ core F k (10^21)).card+2 ≤ 5*10^21 by omega)) _)
  omega

#print axioms exclude_first
#print axioms rich_bound
#print axioms few_not_rich
#print axioms rich_high_misses
end
end Erdos614.Odd.Small
