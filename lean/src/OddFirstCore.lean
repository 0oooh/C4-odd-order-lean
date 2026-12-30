module
public import OddFirstDefs

/-!
# Quantitative first profile at one deletion

A low column belongs to the core if it has m single witnesses. When
m bounds every deficiency, distinct core columns have disjoint supports.
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem core_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    {m : ℕ} (hp : 0 < m) (hd : ∀ x, delta G q x ≤ (m:ℤ)) :
    ∀ x ∈ core G q m, ∀ y ∈ core G q m, x ≠ y →
      Disjoint (G.neighborSet x) (G.neighborSet y) := by
  intro x hx y hy hne
  obtain ⟨_,hmx⟩ := (mem_core G q).mp hx
  obtain ⟨yl,hmy⟩ := (mem_core G q).mp hy
  obtain ⟨b,hb'⟩ := card_pos.mp (hp.trans_le hmy)
  have hb := (mem_singles G q).mp hb'
  have hm : (∑ i, Witness.miss G b i) < m := by
    have e := Witness.accounting free hb
    have d := hd y
    unfold delta at d
    rw [pow_two] at hn
    omega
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
  have := (mem_lowSet G q).mp yl
  omega

theorem first_delta (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)-2) (hl : q ≤ (lowSet G q).card) (x : Fin n) :
    delta G q x ≤ (ones G q).card := by
  by_cases low : x ∈ lowSet G q
  · let f := fun i => delta G q i + if delta G q i = 1 then (1:ℤ) else 0
    have lb : (∑ _i ∈ (lowSet G q).erase x, (2:ℤ)) ≤
        ∑ i ∈ (lowSet G q).erase x, f i := by
      refine sum_le_sum fun i hi => ?_
      have := low_delta G q (mem_erase.mp hi).2
      unfold f
      split <;> omega
    rw [sum_const,nsmul_eq_mul] at lb
    have eq : (∑ i ∈ lowSet G q, f i) = W G q + (ones G q).card := by
      simp only [f,sum_add_distrib,sum_low_delta G q cap,← sum_filter,sum_const,nsmul_eq_mul,
        mul_one,ones]
    rw [← add_sum_erase _ _ low] at eq
    have fx : delta G q x ≤ f x := by unfold f; split <;> omega
    have := card_erase_add_one low
    omega
  have := outside_low G q cap (mem_compl.mpr low)
  unfold delta
  omega

def rich := (twos G q).filter fun y => q ≤ 2*(Xy G q y).card

theorem rich_core (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) {m : ℕ} (hq : 2*m ≤ q) :
    rich G q ⊆ core G q m := by
  intro y hy
  obtain ⟨two,many⟩ := mem_filter.mp hy
  have h : Xy G q y ⊆ singles G q y :=
    fun i hi => (mem_singles G q).mpr (single_of_two G q free hn cap two hi)
  exact (mem_core G q).mpr ⟨(mem_filter.mp two).1,le_trans (by omega) (card_le_card h)⟩

#print axioms core_disjoint
#print axioms first_delta
#print axioms rich_core
end
end Erdos614.Odd.Small
