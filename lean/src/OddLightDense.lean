module

public import OddLightPair

/-!
# Density of the auxiliary graph for small P

Remove every good row that touches P or a low vertex of deficiency
greater than one. Each remaining row has a neighbor on the opposite
side T, since a single witness would put the first endpoint in P.
Counting incidences with T forces many rows with exactly one such
neighbor. Distinct rows represent distinct pairs by the codegree bound.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private def badLow := P G q ∪ ((lowSet G q).filter fun i => G.degree i ≠ q)
private def excluded := (badLow G q).biUnion fun y => G.neighborFinset y

private theorem few_excluded (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (hp : 1000*(P G q).card ≤ q)
    (far : 100000*(2*q - (lowSet G q).card) ≤ q) :
    1000 * (excluded G q).card ≤ 2*q^2 := by
  have step (i) (hi : i ∈ lowSet G q) :
      (if G.degree i ≠ q then (1:ℤ) else 0) + 1 ≤ delta G q i := by
    have := (mem_lowSet G q).mp hi
    unfold delta
    split <;> omega
  have h := sum_le_sum step
  rw [sum_low_delta G q cap, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  have bad : 1000 * (badLow G q).card ≤ 2*q := by
    have hu := card_union_le (P G q) ((lowSet G q).filter fun i => G.degree i ≠ q)
    unfold badLow
    omega
  have size : (excluded G q).card ≤ (badLow G q).card*q := by
    refine card_biUnion_le_card_mul _ _ q fun y hy => ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    rcases mem_union.mp hy with hy | hy
    · exact (mem_P.mp hy).1
    exact (mem_lowSet G q).mp (mem_filter.mp hy).1
  exact (Nat.mul_le_mul_left 1000 size).trans
    (by rw [← mul_assoc,pow_two,← mul_assoc]; exact Nat.mul_le_mul_right q bad)

private theorem clean_low {i y : Fin n} (clean : i ∉ excluded G q)
    (hy : y ∈ lowSet G q) (hiy : G.Adj i y) : G.degree y = q ∧ y ∉ P G q := by
  have avoid : y ∉ badLow G q := fun h => clean (mem_biUnion.mpr
    ⟨y,h,(G.mem_neighborFinset y i).mpr hiy.symm⟩)
  exact ⟨by_contra fun h => avoid (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)),
    fun h => avoid (mem_union_left _ h)⟩

private theorem unique_hit {S : Finset (Fin n)} {i : Fin n} (h : hits G S i = 1) :
    ∃ y ∈ S, G.Adj i y ∧ ∀ z ∈ S, G.Adj i z → z = y := by
  unfold hits at h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter (G.Adj i)).card by omega)
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,
    fun z hz hiz => card_le_one.mp h.le z (mem_filter.mpr ⟨hz,hiz⟩) y hy⟩

private theorem opposite_hit (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {S : Finset (Fin n)} (low : S ⊆ lowSet G q)
    {i : Fin n} (hi : i ∈ good G q S \ excluded G q) :
    1 ≤ hits G (lowSet G q \ S) i := by
  obtain ⟨hg,hc⟩ := mem_sdiff.mp hi
  obtain ⟨di,hs⟩ := (mem_filter.mp hg).2
  obtain ⟨y,hy,hiy,only⟩ := unique_hit G hs
  obtain ⟨dy,avoid⟩ := clean_low G q hc (low hy) hiy
  by_contra! no
  have single : Witness.Single G q i y := by
    refine ⟨di,hiy,?_⟩
    intro z hz
    obtain ⟨ne,hz'⟩ := mem_erase.mp hz
    have hiz := (G.mem_neighborFinset i z).mp hz'
    have nz : z ∉ S := fun hzS => ne (only z hzS hiz)
    have hzl : z ∉ lowSet G q := by
      intro hzL
      have pos : 0 < hits G (lowSet G q \ S) i := card_pos.mpr
        ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzL,nz⟩,hiz⟩⟩
      omega
    exact outside_low G q cap (mem_compl.mpr hzl)
  have ui : u G i = 0 := by simp [single_u free hn single,delta,dy]
  exact avoid (mem_P.mpr ⟨dy.le,i,mem_completeRows_iff.mpr ⟨di,ui⟩,hiy⟩)

private theorem represents (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} (low : S ⊆ lowSet G q) {i : Fin n}
    (hi : i ∈ good G q S \ excluded G q) (ht : hits G (lowSet G q \ S) i = 1) :
    ∃ y ∈ S, ∃ w ∈ lowSet G q \ S, Twin G q i y w := by
  obtain ⟨hg,hc⟩ := mem_sdiff.mp hi
  obtain ⟨di,hs⟩ := (mem_filter.mp hg).2
  obtain ⟨y,hy,hiy,only⟩ := unique_hit G hs
  obtain ⟨w,hw,hiw,other⟩ := unique_hit G ht
  obtain ⟨hwL,hwS⟩ := mem_sdiff.mp hw
  have ne : y ≠ w := by rintro rfl; contradiction
  refine ⟨y,hy,w,hw,di,hiy,hiw,ne,(clean_low G q hc (low hy) hiy).1,
    (clean_low G q hc hwL hiw).1,?_⟩
  intro z hiz nzy nzw
  apply outside_low G q cap
  exact mem_compl.mpr fun hz => nzw (other z
    (mem_sdiff.mpr ⟨hz,fun hzS => nzy (only z hzS hiz)⟩) hiz)

private theorem count_pairs (free : Sparse G 2) (S T R : Finset (Fin n))
    (cover : ∀ i ∈ R, ∃ y ∈ S, ∃ w ∈ T, Twin G q i y w) :
    R.card ≤ ∑ y ∈ S, (T.filter fun w => ∃ i, Twin G q i y w).card := by
  let rows := fun y w => univ.filter fun i => Twin G q i y w
  let partners := fun y => T.filter fun w => ∃ i, Twin G q i y w
  have sub : R ⊆ S.biUnion (fun y => (partners y).biUnion (rows y)) := by
    intro i hi
    obtain ⟨y,hy,w,hw,twin⟩ := cover i hi
    exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,i,twin⟩,
      mem_filter.mpr ⟨mem_univ _,twin⟩⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun y _ => ?_))
  have bound : ∀ w ∈ partners y, (rows y w).card ≤ 1 := by
    intro w _
    exact card_le_one.mpr fun i hi j hj =>
      Twin.row_eq (mem_filter.mp hi).2 free (mem_filter.mp hj).2
  simpa [partners] using card_biUnion_le_card_mul (partners y) (rows y) 1 bound

/-- Dense auxiliary graph in the far branch with small P. -/
theorem light_dense (S : Finset (Fin n)) (low : S ⊆ lowSet G q)
    (free : Sparse G 2) (hn : n = q^2+q) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q : ℤ)) (small : (lowSet G q \ S).card ≤ q)
    (hp : 1000*(P G q).card ≤ q)
    (far : 100000*(2*q - (lowSet G q).card) ≤ q)
    (many : 993*q^2 ≤ 1000*(good G q S).card) :
    98*q^2 ≤ 100*(∑ y ∈ S, ((lowSet G q \ S).filter fun w => ∃ i, Twin G q i y w).card) := by
  let T := lowSet G q \ S
  let R := good G q S \ excluded G q
  have clean : 991*q^2 ≤ 1000*R.card := by
    have a := few_excluded G q cap hw hp far
    have b := card_sdiff_add_card (good G q S) (excluded G q)
    have c := card_le_card (subset_union_left (s₁ := good G q S) (s₂ := excluded G q))
    unfold R
    omega
  have incidence : (∑ i ∈ R, hits G T i) ≤ q^2 := by
    rw [transpose_hits]
    have each (w) (hwT : w ∈ T) : hits G R w ≤ q := by
      have sub : R.filter (G.Adj w) ⊆ G.neighborFinset w :=
        fun i hi => (G.mem_neighborFinset w i).mpr (mem_filter.mp hi).2
      exact (card_le_card sub).trans ((G.card_neighborFinset_eq_degree w).le.trans
        ((mem_lowSet G q).mp (mem_sdiff.mp hwT).1))
    exact (sum_le_sum each).trans (by
      rw [sum_const,smul_eq_mul,pow_two]
      exact Nat.mul_le_mul_right q small)
  have cost (i) (hi : i ∈ R) :
      2 ≤ hits G T i + (if hits G T i = 1 then 1 else 0) := by
    have pos : 1 ≤ hits G T i := opposite_hit G q free hn cap low hi
    split <;> omega
  have paid := sum_le_sum cost
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one] at paid
  have rows := count_pairs G q free S T (R.filter fun i => hits G T i = 1)
    (fun _ hi => represents G q cap low (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  change 98*q^2 ≤ 100*(∑ y ∈ S, (T.filter fun w => ∃ i, Twin G q i y w).card)
  omega

#print axioms light_dense
end
end Erdos614.Odd.Cover
