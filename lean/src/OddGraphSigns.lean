module

public import OddGraphIntegral
public import OddCompleted
public import OddPositive

/-!
# Excluding negative entries of the graph correction

Positive low entries and retained high incidences occupy distinct positions
in the binary completion. A deficit or outside degree at least q/4 identifies
the only columns which might lack enough high incidences for the sign test.
-/

public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- The two tests are made on the original vertices, before deleting rows. -/
private def thinColumns : Finset ↥(L G q) :=
  univ.filter fun j => (q : ℤ) ≤ 4 * delta G q j ∨
    q ≤ 4 * (G.neighborFinset j ∩ (R G q)ᶜ).card

private theorem thin_card (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 0 < q) (hw : W G q ≤ 2 * (q : ℤ)) (good : X G q = ∅) :
    (thinColumns G q).card ≤ 136 := by
  let Z := (R G q)ᶜ
  let A := univ.filter fun i => (q : ℤ) ≤ 4 * delta G q i
  let D := univ.filter fun i => q ≤ 4 * (G.neighborFinset i ∩ Z).card
  have ha : A.card ≤ 8 := by
    have lo : (A.card : ℤ) * q ≤ 4 * W G q := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_delta, mul_sum]
      refine (sum_le_sum (fun i hi => show (q : ℤ) ≤ 4 * delta G q i from
        (mem_filter.mp hi).2)).trans ?_
      exact sum_le_univ_sum_of_nonneg fun i => mul_nonneg (by decide) (delta_nonneg cap i)
    have le : (A.card : ℤ) ≤ 8 := by
      apply le_of_mul_le_mul_right _ (show (0:ℤ) < q by exact_mod_cast hq)
      linarith only [lo,hw]
    exact_mod_cast le
  have hz : Z.card ≤ 2*q := by
    have h := (split_plane G q cap).2
    rw [good,card_empty,add_zero] at h
    have := low_size G q cap
    unfold Z
    omega
  have hd : D.card ≤ 128 := by
    have freq := frequency G q hf cap Z 4
    have hs := Nat.pow_le_pow_left hz 2
    have ht := Nat.mul_le_mul (show q+1 ≤ 2*q by omega) hz
    apply le_of_mul_le_mul_right _ (pow_pos hq 2)
    unfold D
    linarith only [freq,hs,ht]
  have hb : (thinColumns G q).card ≤ (A ∪ D).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    rcases (mem_filter.mp hi).2 with hl | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hr⟩)
  exact (hb.trans (card_union_le _ _)).trans (by omega)

private theorem ordinary_support (i : ↥(L G q)) (hi : i ∉ thinColumns G q) :
    q+3 ≤ 2*(columnRows G q i).card := by
  have hx : ¬ ((q : ℤ) ≤ 4 * delta G q i ∨ q ≤ 4 * (G.neighborFinset i ∩ (R G q)ᶜ).card) :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : (G.neighborFinset i ∩ (R G q)ᶜ).card + (G.neighborFinset i ∩ R G q).card =
      G.degree i := by
    rw [show G.neighborFinset i ∩ (R G q)ᶜ = G.neighborFinset i \ R G q by ext; simp,
      card_sdiff_add_card_inter,SimpleGraph.card_neighborFinset_eq_degree]
  rw [card_columnRows]
  unfold delta at hx
  omega

variable (K : Matrix ↥(L G q) ↥(L G q) ℝ)

/-- The two disjoint parts of a completed column occupy at most q+1 positions. -/
theorem graph_capacity (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hx : X G q = ∅) (inj : Function.Injective (incidenceBlock G q).mulVec)
    (hk : CorrectionSpec G q K) (j : ↥(L G q)) :
    (Signs.positive (fun i j => K i j) j).card + (columnRows G q j).card ≤ q+1 := by
  obtain ⟨S,hs⟩ := completed_rows G q K hf cap hx inj hk
  let A := (Signs.positive (fun i j => K i j) j).image Subtype.val
  let D := (columnRows G q j).image Subtype.val
  have dis : Disjoint A D := by
    refine disjoint_left.mpr fun v ha hd => ?_
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨r,_,hr⟩ := mem_image.mp hd
    have lo := (mem_lowSet G q).mp i.prop
    have high := (mem_H G q).mp ((mem_R G q).mp r.prop).1
    rw [hi] at lo
    rw [hr] at high
    omega
  have sub : A ∪ D ⊆ S.row j := by
    intro v hv
    rw [S.symm j v,hs]
    rcases mem_union.mp hv with ha | hd
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hpos : 0 < K i j := (mem_filter.mp hi).2
      refine (completed_binary G q K hf cap hx inj hk i j).resolve_left ?_
      rw [completed, Matrix.add_apply, lifted_low, SimpleGraph.adjMatrix_apply]
      split <;> linarith only [hpos]
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
      rw [completed_on_R, SimpleGraph.adjMatrix_apply, ite_eq_left ((mem_columnRows G q).mp hr)]
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, S.regular] at h
  unfold A D at h
  rw [card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ Subtype.val_injective] at h
  exact h

private theorem graph_totals (hk : CorrectionSpec G q K) (r : ↥(R G q)) (j : ↥(L G q)) :
    0 ≤ ∑ i with r ∈ columnRows G q (i : ↥(L G q)).val, K i j := by
  have h := congrArg (fun A : Matrix ↥(R G q) ↥(L G q) ℝ => A r j) hk.1.1
  have e : (∑ i with r ∈ columnRows G q (i : ↥(L G q)).val, K i j) = (U G r j : ℝ) := by
    simpa only [Matrix.mul_apply, incidenceBlock, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Matrix.map_apply, missingBlock, sum_filter, mem_columnRows] using h
  rw [e]
  exact_mod_cast U_nonneg G r j

theorem graph_nonnegative (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ)) {b : ℕ}
    (many : (10000000000000000000 + 2*b)*q ≤ (C G q).card)
    (hk : CorrectionSpec G q K)
    (budget : (∑ j, ((Signs.positive (fun i j => K i j) j).erase j).card) ≤
      (∑ j, (Signs.negative (fun i j => K i j) j).card) + 2*b) :
    ∀ i j, 0 ≤ K i j := by
  have base : 10000000000000000000*q ≤ (C G q).card :=
    (Nat.mul_le_mul_right q (Nat.le_add_right _ _)).trans many
  have hx := no_X G q hf hn cap hq hw base
  have inj := graph_injective G q hf hn cap hq hw base
  have hb := thin_card G q hf cap (by omega) (by omega) hx
  have m : 274 + 2*b ≤ q := by
    have h : 10000000000000000000 + 2*b ≤ q+2 := by
      apply le_of_mul_le_mul_right _ (show 0 < q by omega)
      have he : (C G q).card ≤ n := by simpa using card_le_univ (C G q)
      linarith only [he,hn,many,hq]
    omega
  refine Signs.nonnegative (fun i j => K i j) (fun i : ↥(L G q) => columnRows G q i)
    (thinColumns G q) q b (274 + 2*b) ?_ ?_ ?_
    (graph_capacity G q K hf cap hx inj hk) (ordinary_support G q) ?_ ?_ (by omega)
  · intro i j
    exact congrArg (fun A : Matrix ↥(L G q) ↥(L G q) ℝ => A j i) hk.1.2.1
  · intro i j ne
    convert column_overlap G q hf (fun e => ne (Subtype.ext e)) using 1
    congr 3
    exact Subsingleton.elim _ _
  · intro r j
    convert graph_totals G q K hk r j using 1
    congr 3
  · intro j
    rw [card_columnRows]
    exact uniform_support_of_many G q hf hn cap m
      ((Nat.mul_le_mul_right q (by omega)).trans many) j
  · convert budget using 1
    refine sum_congr rfl fun j _ => ?_
    congr 2
    exact Subsingleton.elim _ _

#print axioms graph_capacity
#print axioms graph_nonnegative

end
end Erdos614.Odd.Plane
