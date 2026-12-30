module

public import OddConflictRows

/-!
# A shared neighbor forces a large zero rectangle

At a pair of surviving low vertices with a common neighbor, one endpoint
has few single witnesses. Its many rows of weight one supply the columns
of the rectangle. Commutation and saturation then force all entries in
the selected high rows to vanish.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)
variable {S : Finset (Fin n)} {h : ℕ} {y z i : Fin n}

namespace Conflict

/-- Choose a side with fewer than h single witnesses. -/
theorem few_singles (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (low : S ⊆ lowSet G q)
    (hp : 0 < h) (_hy : y ∈ survivors G q S h) (hz : z ∈ survivors G q S h)
    (ne : y ≠ z) (share : ¬ Disjoint (G.neighborSet y) (G.neighborSet z)) :
    (singles G q z).card < h ∨ (singles G q y).card < h := by
  by_contra! both
  obtain ⟨b,hb'⟩ := card_pos.mp (hp.trans_le both.1)
  have hb := (mem_singles G q).mp hb'
  have hm := single_misses G q free hn cap hz hb
  have hex : ∃ a ∈ singles G q y, Witness.slot G b a = 1 := by
    by_contra! hall
    have he : (∑ a ∈ singles G q y, Witness.miss G b a) = (singles G q y).card := by
      have h1 (a : Fin n) (ha : a ∈ singles G q y) : Witness.miss G b a = 1 := by
        have := Witness.bound free b a
        have := hall a ha
        unfold Witness.miss
        omega
      simpa using sum_const_nat h1
    have ht := sum_le_sum_of_subset (f := Witness.miss G b) (subset_univ (singles G q y))
    omega
  obtain ⟨a,ha',hab⟩ := hex
  have ha := (mem_singles G q).mp ha'
  apply share
  apply Witness.disjoint free (by rw [hn,pow_two]) ha hb _ hab
  intro haz
  have := ha.rest z (mem_erase.mpr ⟨ne.symm,(G.mem_neighborFinset a z).mpr haz⟩)
  have := (mem_lowSet G q).mp (low (mem_filter.mp hz).1)
  omega

theorem some_slot (free : Sparse G 2) {J : Finset (Fin n)}
    (small : u G i < (J.card:ℤ)) : ∃ j ∈ J, Witness.slot G j i = 1 := by
  by_contra! no
  have all (j) (hj : j ∈ J) : U G i j = 1 := by
    rw [U_symm]
    have := Witness.bound free j i
    have := no j hj
    simp only [U,Matrix.of_apply,Witness.miss]
    omega
  have h : (∑ j ∈ J, U G i j) ≤ u G i :=
    sum_le_univ_sum_of_nonneg fun j => U_nonneg G i j
  rw [sum_congr rfl all,sum_const,nsmul_eq_mul,mul_one] at h
  omega

/-- A row seeing y cannot see z. Its low neighbors have no missing
incidence to z, so that commutation uses only the high neighbors. -/
theorem high_column (free : Sparse G 2)
    (hy : y ∈ S) (hz : z ∈ S) (ne : y ≠ z)
    (zero : U G y z = 0) (hi : i ∈ rows G q S y)
    (avoid : ∀ v ∈ rest G y i, v ∈ lowSet G q → U G v z = 0) :
    (∑ v ∈ G.neighborFinset i \ lowSet G q, U G v z) =
      delta G q z + ∑ v ∈ G.neighborFinset z, U G i v := by
  have hiz : ¬ G.Adj i z := fun e =>
    outside G q hy hi (mem_erase.mpr ⟨ne.symm,(G.mem_neighborFinset i z).mpr e⟩) hz
  have eq : (∑ v ∈ G.neighborFinset i \ lowSet G q, U G v z) =
      ∑ v ∈ G.neighborFinset i, U G v z := by
    apply sum_subset sdiff_subset
    intro v hv h
    by_cases e : v = y
    · rw [e,zero]
    refine avoid v (mem_erase.mpr ⟨e,hv⟩) ?_
    by_contra e'
    exact h (mem_sdiff.mpr ⟨hv,e'⟩)
  have comm := commutator G q free i z
  have de : delta G q i = 0 := by simp [delta, full G q hi]
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply, ite_eq_right hiz, sub_zero, one_mul,de,sub_zero] at comm
  rw [eq]
  omega

/-- Saturation at one representative gives slots at every representative. -/
theorem saturate (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    {J : Finset (Fin n)}
    (fullJ : ∀ j ∈ J, G.degree j = q+1)
    (linkJ : ∀ j ∈ J, G.Adj j z) (massJ : ∀ j ∈ J, u G j = delta G q z)
    (small : u G i < (J.card:ℤ))
    (comm : (∑ v ∈ G.neighborFinset i \ lowSet G q, U G v z) =
      delta G q z + ∑ v ∈ G.neighborFinset z, U G i v) :
    ∀ v ∈ G.neighborFinset i \ lowSet G q, ∀ j ∈ J, ∀ w, G.Adj j w → w ≠ z →
      U G v w = 0 := by
  let H := G.neighborFinset i \ lowSet G q
  have sub : H ⊆ G.neighborFinset i := sdiff_subset
  have deg (j) (hj : j ∈ J) (v) (hv : v ∈ H) : G.degree v = G.degree j := by
    rw [fullJ j hj]
    exact outside_low G q cap (mem_compl.mpr (mem_sdiff.mp hv).2)
  obtain ⟨b,hb,slot⟩ := some_slot G free small
  have cut : (∑ v ∈ H, U G v z) ≤ u G b := by
    have r := Witness.rectangle free slot sub (deg b hb)
    have s : (∑ v ∈ H, Witness.miss G v z) ≤ ∑ v, Witness.miss G b v :=
      le_trans (sum_le_sum fun v _ => single_le_sum (f := Witness.miss G v)
        (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset b z).mpr (linkJ b hb))) r
    simp only [u,U,Matrix.of_apply,← Nat.cast_sum]
    exact_mod_cast s
  rw [massJ b hb] at cut
  change (∑ v ∈ H, U G v z) = _ at comm
  have nn : 0 ≤ ∑ v ∈ G.neighborFinset z, U G i v :=
    sum_nonneg fun v _ => U_nonneg G i v
  intro v hv j hj w hw ne
  have sl : Witness.slot G j i = 1 := by
    have le := single_le_sum (f := U G i) (fun t _ => U_nonneg G i t)
      ((G.mem_neighborFinset z j).mpr (linkJ j hj).symm)
    have hz : U G i j = 0 := by have := U_nonneg G i j; omega
    rw [U_symm] at hz
    have := Witness.bound free j i
    simp only [U,Matrix.of_apply,Witness.miss] at hz
    omega
  have paid : (∑ t, Witness.miss G j t) ≤ ∑ t ∈ H, Witness.miss G t z := by
    have le : u G j ≤ ∑ t ∈ H, U G t z := by rw [massJ j hj]; omega
    simp only [u,U,Matrix.of_apply,← Nat.cast_sum] at le
    exact_mod_cast le
  have he := Witness.saturated free sl sub (deg j hj) (linkJ j hj) paid hv hw ne
  simp only [U, Matrix.of_apply,he,Nat.cast_zero]

end Conflict

open Conflict

private theorem conflict_ordered (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)) (small : 10*h ≤ q)
    (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    (hy : y ∈ survivors G q S h) (hz : z ∈ survivors G q S h)
    (ne : y ≠ z) (zero : U G y z = 0) (few : (singles G q z).card < h) :
    ∃ V T : Finset (Fin n), V ⊆ (lowSet G q)ᶜ ∧ T ⊆ lowSet G q \ S ∧
      (lowSet G q)ᶜ.card ≤ V.card + 5*q*h ∧ q ≤ T.card + 4*h ∧
      (∀ v ∈ V, ∀ w ∈ T, U G v w = 0) := by
  obtain ⟨J,subJ,bigJ,one⟩ := row_count G q free cap hw low large hz few
  have hyS := (mem_filter.mp hy).1
  have hzS := (mem_filter.mp hz).1
  obtain ⟨T,out,len,rep⟩ := targets G q free cap hzS subJ one
  have bigT : q+3 ≤ T.card + 4*h := by omega
  obtain ⟨I,subI,bigI,light,goodI⟩ := retained G q free cap hw low large hy T out bigT
  refine ⟨(I.biUnion (rest G y)) \ lowSet G q, T, fun _ hv =>
    mem_compl.mpr (mem_sdiff.mp hv).2, out,
    retained_union G q free hn cap hw low large hyS subI bigI, by omega, ?_⟩
  have column (w) (hwT : w ∈ T) : U G w z = 0 := by
    have hwz : w ≠ z := fun h => (mem_sdiff.mp (out hwT)).2 (h.symm ▸ hzS)
    obtain ⟨j,hj,e⟩ := rep w hwT
    exact (U_zero_iff hwz).mpr ⟨j,e.symm,(link G q (subJ hj)).symm⟩
  have fullJ (j) (hj : j ∈ J) : G.degree j = q+1 := full G q (subJ hj)
  have linkJ (j) (hj : j ∈ J) : G.Adj j z := link G q (subJ hj)
  have massJ (j) (hj : j ∈ J) : u G j = delta G q z := by
    rw [Conflict.mass G q free hn (subJ hj),one j hj]
    omega
  have dy : delta G q y ≤ h := by
    have he := (mem_filter.mp hy).2
    rw [B_eq G q cap hyS] at he
    omega
  intro v hv w hwT
  obtain ⟨inV,hvL⟩ := mem_sdiff.mp hv
  obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp inV
  obtain ⟨j,hj,hjw⟩ := rep w hwT
  have smallI : u G i < (J.card:ℤ) := by
    rw [Conflict.mass G q free hn (subI hi)]
    have := light i hi
    omega
  have comm := high_column G q free hyS hzS ne zero (subI hi)
    (fun a ha hl => column a (goodI i hi a ha hl))
  exact saturate G q free cap fullJ linkJ massJ smallI comm v
    (mem_sdiff.mpr ⟨(mem_erase.mp hiv).2,hvL⟩) j hj w hjw
    (fun h => (mem_sdiff.mp (out hwT)).2 (h.symm ▸ hzS))

/-- The conflict argument works for any positive threshold at most q/10.
It requires no further hypothesis on the size of the low set. -/
theorem conflict_rectangle_of_cut (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (hp : 0 < h) (small : 10*h ≤ q)
    (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    (hy : y ∈ survivors G q S h) (hz : z ∈ survivors G q S h)
    (ne : y ≠ z) (share : ¬ Disjoint (G.neighborSet y) (G.neighborSet z)) :
    ∃ V T : Finset (Fin n), V ⊆ (lowSet G q)ᶜ ∧ T ⊆ lowSet G q \ S ∧
      (lowSet G q)ᶜ.card ≤ V.card + 5*q*h ∧ q ≤ T.card + 4*h ∧
      (∀ v ∈ V, ∀ w ∈ T, U G v w = 0) := by
  have zero : U G y z = 0 := by
    apply (U_zero_iff ne).mpr
    obtain ⟨v,hv,hv'⟩ := Set.not_disjoint_iff.mp share
    exact ⟨v,hv,hv'⟩
  rcases few_singles G q free hn cap low hp hy hz ne share with few|few
  · exact conflict_ordered G q free hn cap hw small low large hy hz ne zero few
  · exact conflict_ordered G q free hn cap hw small low large hz hy ne.symm
      ((U_symm G z y).trans zero) few

theorem conflict_rectangle (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (hq : 10^12 ≤ q) (hdef : h = q / 10^12)
    (low : S ⊆ lowSet G q) (large : q ≤ S.card + 1)
    (hy : y ∈ survivors G q S h) (hz : z ∈ survivors G q S h)
    (ne : y ≠ z) (share : ¬ Disjoint (G.neighborSet y) (G.neighborSet z)) :
    ∃ V T : Finset (Fin n), V ⊆ (lowSet G q)ᶜ ∧ T ⊆ lowSet G q \ S ∧
      (lowSet G q)ᶜ.card ≤ V.card + 5*q*h ∧ q ≤ T.card + 4*h ∧
      (∀ v ∈ V, ∀ w ∈ T, U G v w = 0) := by
  norm_num at hdef hq
  exact conflict_rectangle_of_cut G q free hn cap hw (by omega) (by omega)
    low large hy hz ne share

#print axioms Conflict.few_singles
#print axioms Conflict.high_column
#print axioms Conflict.saturate
#print axioms conflict_rectangle_of_cut
#print axioms conflict_rectangle

end
end Erdos614.Odd.Cover
