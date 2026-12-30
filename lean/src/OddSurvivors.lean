module

public import OddCover
public import OddCap

/-!
# Single witnesses among the selected low vertices

After the estimate (C), an outside low vertex can spoil at most
one candidate witness per selected vertex. If the total outside
count leaves room for twice the cutoff, the survivors can be
adjoined simultaneously.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

def singles (y : Fin n) :=
  univ.filter fun i => Witness.Single G q i y

def survivors (S : Finset (Fin n)) (h : ℕ) :=
  S.filter fun y => B G q S y ≤ h

theorem mem_singles {i y : Fin n} :
    i ∈ singles G q y ↔ Witness.Single G q i y := by simp [singles]

/-- A single low vertex outside S spoils at most one neighbor of y. -/
theorem single_count (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) :
    hits G (good G q S) y ≤ (singles G q y).card + (lowSet G q \ S).card := by
  let T := lowSet G q \ S
  let F := fun z => (G.commonNeighbors y z).toFinset
  have ht : (T.biUnion F).card ≤ T.card := by
    refine card_biUnion_le.trans ?_
    have he (z) (hz : z ∈ T) : (F z).card ≤ 1 := by
      rw [show F z = (G.commonNeighbors y z).toFinset from rfl, Set.toFinset_card]
      exact codegree_bound G (by decide) free (by
        rintro rfl
        exact (mem_sdiff.mp hz).2 hy)
    simpa using sum_le_sum he
  have hsub : (good G q S).filter (G.Adj y) ⊆ singles G q y ∪ T.biUnion F := by
    intro i hi
    obtain ⟨hi',hyi⟩ := mem_filter.mp hi
    obtain ⟨hd,hits1⟩ := (mem_filter.mp hi').2
    by_cases hb : i ∈ T.biUnion F
    · exact mem_union_right _ hb
    apply mem_union_left
    refine (mem_singles G q).mpr ⟨hd,hyi.symm,?_⟩
    intro z hz
    obtain ⟨hne,hz'⟩ := mem_erase.mp hz
    have hiz := (G.mem_neighborFinset i z).mp hz'
    have hzS : z ∉ S := by
      intro hm
      have hc : (S.filter (G.Adj i)).card ≤ 1 := hits1.le
      exact hne (card_le_one.mp hc z (mem_filter.mpr ⟨hm,hiz⟩) y
        (mem_filter.mpr ⟨hy,hyi.symm⟩))
    have := cap z
    by_contra hn
    have hzT : z ∈ T := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hzS⟩
    exact hb (mem_biUnion.mpr ⟨z,hzT,Set.mem_toFinset.mpr
      (G.mem_commonNeighbors.mpr ⟨hyi,hiz.symm⟩)⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

theorem single_budget (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) :
    (q : ℤ) + 1 ≤ B G q S y + (singles G q y).card + (lowSet G q \ S).card := by
  have := single_count G q free cap hy
  unfold B
  omega

theorem many_singles (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {S : Finset (Fin n)} {h : ℕ} (room : (lowSet G q \ S).card + 2*h ≤ q)
    {y : Fin n} (hy : y ∈ survivors G q S h) :
    h < (singles G q y).card := by
  obtain ⟨hyS,hby⟩ := mem_filter.mp hy
  have := single_budget G q free cap hyS
  omega

/-- A single witness for a survivor misses fewer than h vertices. -/
theorem single_misses (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {S : Finset (Fin n)} {h : ℕ} {y b : Fin n}
    (hy : y ∈ survivors G q S h) (hb : Witness.Single G q b y) :
    (∑ i, Witness.miss G b i) < h := by
  obtain ⟨hyS,hby⟩ := mem_filter.mp hy
  rw [B_eq G q cap hyS, delta] at hby
  have := Witness.accounting free hb
  rw [pow_two] at hn
  omega

theorem survivors_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {S : Finset (Fin n)}
    (low : ∀ y ∈ S, G.degree y ≤ q)
    {h : ℕ} (room : (lowSet G q \ S).card + 2*h ≤ q) :
    ∀ x ∈ survivors G q S h, ∀ y ∈ survivors G q S h, x ≠ y →
      Disjoint (G.neighborSet x) (G.neighborSet y) := by
  intro x hx y hy hne
  have hmx := many_singles G q free cap room hx
  have hmy := many_singles G q free cap room hy
  obtain ⟨b,hb'⟩ := card_pos.mp (Nat.zero_lt_of_lt hmy)
  have hb := (mem_singles G q).mp hb'
  have hm := single_misses G q free hn cap hy hb
  have hex : ∃ a ∈ singles G q x, Witness.slot G b a = 1 := by
    by_contra! hall
    have he : (∑ a ∈ singles G q x, Witness.miss G b a) = (singles G q x).card := by
      have h1 (a) (ha : a ∈ singles G q x) : Witness.miss G b a = 1 := by
        have := Witness.bound free b a
        have := hall a ha
        unfold Witness.miss
        omega
      simpa using sum_const_nat h1
    have ht := sum_le_sum_of_subset (f := Witness.miss G b) (subset_univ (singles G q x))
    omega
  obtain ⟨a,ha',hab⟩ := hex
  have ha := (mem_singles G q).mp ha'
  apply Witness.disjoint free (by rw [hn,pow_two]) ha hb _ hab
  intro hay
  have := ha.rest y (mem_erase.mpr ⟨hne.symm,(G.mem_neighborFinset a y).mpr hay⟩)
  have := low y (mem_filter.mp hy).1
  omega

/-- The total cost pays at least h+1 for each discarded vertex. -/
theorem survivor_loss (cap : ∀ i, G.degree i ≤ q+1) (S : Finset (Fin n)) (h : ℕ) :
    ((S \ survivors G q S h).card : ℤ) * (h+1) ≤ ∑ y ∈ S, B G q S y := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := B G q S)
    (sdiff_subset (s := S) (t := survivors G q S h)) ?_)
  · refine sum_le_sum fun y hy => ?_
    obtain ⟨hyS,hy'⟩ := mem_sdiff.mp hy
    have hb : ¬ B G q S y ≤ (h : ℤ) :=
      fun hh => hy' (mem_filter.mpr ⟨hyS,hh⟩)
    omega
  · intro y hy _
    rw [B_eq G q cap hy]
    have := delta_nonneg cap y
    omega

theorem survivor_coverage (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {S : Finset (Fin n)}
    (low : ∀ y ∈ S, G.degree y ≤ q) (hP : P G q ⊆ S) (D : Finset (Fin n)) :
    (completeRows G q).card ≤
      ((completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y).card + (S \ D).card*q := by
  let T := (completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y
  have hs : completeRows G q ⊆ T ∪ (S \ D).biUnion (fun y => G.neighborFinset y) := by
    intro i hi
    obtain ⟨y,hy,hiy⟩ := P_covers free hn cap hi
    by_cases hd : y ∈ D
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,y,hd,hiy⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hP hy,hd⟩,
      (G.mem_neighborFinset y i).mpr hiy.symm⟩)
  have hu := card_biUnion_le_card_mul (S \ D) (fun y => G.neighborFinset y) q
    (fun y hy => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact low y (mem_sdiff.mp hy).1)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hu _))

/-- A finite packing in the small outside-low regime, starting with a center in P. -/
theorem selected_packing (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q : ℤ))
    {x : Fin n} (hx : x ∈ P G q) {h K L : ℕ}
    (room : (lowSet G q \ selected G q x).card + 2*h ≤ q)
    (budget : (2*(q : ℤ)+1)*sigma G q x + 5*q+2 < ((K : ℤ)+1)*(h+1))
    (hc : (L+K)*q ≤ (completeRows G q).card) :
    Packing G q K L (survivors G q (selected G q x) h) := by
  let S := selected G q x
  let D := survivors G q S h
  have hd := P_degree free hn cap hx
  have low : ∀ y ∈ S, G.degree y ≤ q := fun _ hy => selected_low G q hd hy
  have hP : P G q ⊆ S := by
    intro y hy
    by_cases he : x = y
    · subst y; exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_P.mp hy).1,
      by rw [P_miss free hn cap hx hy he]; decide⟩)
  have hz : (highMiss G q x).card = 0 := by
    rw [card_eq_zero]
    exact filter_eq_empty_iff.mpr fun i _ hi => hi.2 (P_no_high_miss free hx hi.1)
  have hcost := C G q free hn cap hd (by omega) hw
  have hK : (S \ D).card ≤ K := by
    have hl := lt_of_le_of_lt ((survivor_loss G q cap S h).trans hcost) budget
    have he := lt_of_mul_lt_mul_right hl (show 0 ≤ (h : ℤ)+1 by positivity)
    unfold D
    omega
  refine ⟨survivors_disjoint G q free hn cap low room,
    fun y hy => low y (mem_filter.mp hy).1, ?_, ?_⟩
  · have hs : q ≤ S.card := by
      have he := selected_size G q free hn cap hd
      have h0 : 0 ≤ sigma G q x := sum_nonneg fun y _ => delta_nonneg cap y
      unfold S
      omega
    have hdS : D ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset hdS] at hK
    change q ≤ D.card + K
    omega
  · have he := survivor_coverage G q free hn cap low hP D
    have hk := Nat.mul_le_mul_right q hK
    rw [add_mul] at hc
    change L*q ≤ ((completeRows G q).filter fun i => ∃ y ∈ D, G.Adj i y).card
    omega

#print axioms single_count
#print axioms single_budget
#print axioms many_singles
#print axioms single_misses
#print axioms survivors_disjoint
#print axioms survivor_loss
#print axioms survivor_coverage
#print axioms selected_packing

end
end Erdos614.Odd.Cover
