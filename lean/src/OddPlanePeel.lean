module

public import OddRankSmall
public import OddIntegral

/-!
# Rank on small column sets from a private-row test

Use the full-rank lemma on ordinary columns after deleting the rows
meeting exceptional columns. It then suffices to find one private row
on any possible nonempty support of the remaining coefficients.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

private def discarded (T : Finset (Fin n)) :=
  T.filter fun i => q ≤ 64*(G.neighborFinset i ∩ (R G q)ᶜ).card ∨
    (q:ℤ) ≤ 64*delta G q i

private theorem discarded_card (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 10^100 ≤ q) (hw : W G q ≤ (q:ℤ)-1)
    (hz : (R G q)ᶜ.card ≤ 10^21*q) (T : Finset (Fin n)) :
    (discarded G q T).card ≤ 10^48 := by
  let Z := (R G q)ᶜ
  let E := univ.filter fun i => q ≤ 64*(G.neighborFinset i ∩ Z).card
  let F := univ.filter fun i => (q:ℤ) ≤ 64*delta G q i
  have pos : 0 < q := by omega
  have ef : E.card ≤ 10^47 := by
    have freq : E.card*q^2 ≤ 64^2*(Z.card^2 + (q+1)*Z.card) := frequency G q hf cap Z 64
    have hsum : Z.card + (q+1) ≤ (10^21+2)*q := by unfold Z; omega
    have ub : Z.card ≤ 10^21*q := hz
    apply le_of_mul_le_mul_right _ (pow_pos pos 2)
    linarith only [freq, Nat.mul_le_mul ub hsum, Nat.zero_le (q^2)]
  have ff : F.card ≤ 64 := by
    have le : (F.card:ℤ)*q ≤ 64*W G q := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_delta]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg (s := F) (f := delta G q)
          (fun i => delta_nonneg cap i)) (by decide : (0:ℤ) ≤ 64))
      rw [mul_sum]
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2
    apply le_of_mul_le_mul_right _ pos
    zify
    omega
  have sub : discarded G q T ⊆ E ∪ F := by
    intro i hi
    rcases (mem_filter.mp hi).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem rank_peel (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 10^100 ≤ q) (hw : W G q ≤ (q:ℤ)-1)
    (hz : (R G q)ᶜ.card ≤ 10^21*q)
    (peel : ∀ B : Finset (Fin n), B.Nonempty → B.card ≤ 10^48 →
      ∃ i ∈ B, B.card ≤ (G.neighborFinset i ∩ R G q).card)
    (T : Finset (Fin n)) (_sub : T ⊆ (R G q)ᶜ) (sz : 4*T.card ≤ 7*q)
    (x : Fin n → ℝ) (zero : ∀ r ∈ R G q, ∑ i ∈ T with G.Adj r i, x i = 0) :
    ∀ i ∈ T, x i = 0 := by
  let B := discarded G q T
  let V := T \ B
  let D := B.biUnion (columnRows G q)
  let S (i : Fin n) := columnRows G q i \ D
  have hb : B.card ≤ 10^48 := discarded_card G q hf cap hq hw hz T
  have overlap (i j : Fin n) (ne : i ≠ j) :
      (columnRows G q i ∩ columnRows G q j).card ≤ 1 := column_overlap G q hf ne
  have rows (r : ↥(R G q)) : ∑ i ∈ T with r ∈ columnRows G q i, x i = 0 := by
    simpa only [mem_columnRows] using zero r r.prop
  have reduced (r : ↥(R G q)) : ∑ i ∈ V with r ∈ S i, x i = 0 := by
    by_cases hr : r ∈ D
    · simp [S,hr]
    have eq : (V.filter fun i => r ∈ S i) = (T.filter fun i => r ∈ columnRows G q i) := by
      ext i
      simp only [mem_filter, V, S, mem_sdiff, hr, not_false_eq_true, and_true]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      exact fun hi => hr (mem_biUnion.mpr ⟨i,hi,h.2⟩)
    rw [eq, rows]
  have sizes (i) (hi : i ∈ V) : 19*q/20 ≤ (S i).card := by
    obtain ⟨hit,hib⟩ := mem_sdiff.mp hi
    have small : ¬ (q ≤ 64*(G.neighborFinset i ∩ (R G q)ᶜ).card ∨
        (q:ℤ) ≤ 64*delta G q i) := fun h => hib (mem_filter.mpr ⟨hit,h⟩)
    have split : (G.neighborFinset i ∩ (R G q)ᶜ).card + (columnRows G q i).card =
        G.degree i := by
      rw [card_columnRows, show G.neighborFinset i ∩ (R G q)ᶜ =
        G.neighborFinset i \ R G q by ext; simp, card_sdiff_add_card_inter,
        SimpleGraph.card_neighborFinset_eq_degree]
    have lost : (columnRows G q i).card ≤ (S i).card + B.card :=
      rows_retained overlap hib
    unfold delta at small
    omega
  have gap : V.card < 2*(19*q/20) := by
    have sub : V ⊆ T := sdiff_subset
    have := card_le_card sub
    omega
  have vanish := ColumnRank.full_rank (T := V) (S := S) (x := x)
    (fun i _ j _ ne => (card_le_card
      (inter_subset_inter sdiff_subset sdiff_subset)).trans (column_overlap G q hf ne))
    sizes gap reduced
  let A := T.filter fun i => x i ≠ 0
  have sub : A ⊆ B := by
    intro i hi
    obtain ⟨hit,hx⟩ := mem_filter.mp hi
    by_contra hib
    exact hx (vanish i (mem_sdiff.mpr ⟨hit,hib⟩))
  intro j hj
  by_contra hx
  obtain ⟨i,hi,hsize⟩ := peel A ⟨j,mem_filter.mpr ⟨hj,hx⟩⟩ ((card_le_card sub).trans hb)
  rw [← card_columnRows] at hsize
  obtain ⟨r,hr,priv⟩ := private_row overlap hi hsize
  have row := rows r
  rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨(mem_filter.mp hi).1,hr⟩)] at row
  · exact (mem_filter.mp hi).2 row
  · intro k hk ne
    by_contra nonzero
    exact priv k (mem_filter.mpr ⟨(mem_filter.mp hk).1,nonzero⟩) ne (mem_filter.mp hk).2

#print axioms rank_peel

end
end Erdos614.Odd.Plane
