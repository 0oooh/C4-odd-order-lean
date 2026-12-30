module
public import OddLinear
public import OddIntegral
public import OddObstruction

/-!
# Full rank of small column sets at plane order

Discard columns of high deficiency or with many neighbors outside R.
On the remaining columns the incidence supports remain large enough for
the rank test even after removing all rows meeting a discarded column.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Incidences of column i on the rows in R, indexed as for incidenceBlock. -/
def columnRows (i : Fin n) : Finset ↥(R G q) :=
  univ.filter fun r => G.Adj r i

@[simp] theorem mem_columnRows {i : Fin n} {r : ↥(R G q)} :
    r ∈ columnRows G q i ↔ G.Adj r i := by simp [columnRows]

theorem card_columnRows (i : Fin n) :
    (columnRows G q i).card = (G.neighborFinset i ∩ R G q).card := by
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun r => r ∈ R G q))]
  congr 1
  ext r
  constructor
  · intro hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    exact mem_inter.mpr ⟨(G.mem_neighborFinset i v).mpr
      ((mem_columnRows G q).mp hv).symm,v.prop⟩
  · intro hr
    obtain ⟨hi,hr⟩ := mem_inter.mp hr
    exact mem_image.mpr ⟨⟨r,hr⟩,(mem_columnRows G q).mpr
      ((G.mem_neighborFinset i r).mp hi).symm,rfl⟩

theorem column_overlap (hf : Sparse G 2) {i j : Fin n} (ne : i ≠ j) :
    (columnRows G q i ∩ columnRows G q j).card ≤ 1 := by
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun r => r ∈ R G q))]
  have sub : ((columnRows G q i ∩ columnRows G q j).image Subtype.val) ⊆
      (G.commonNeighbors i j).toFinset := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨hi,hj⟩ := mem_inter.mp hv
    exact Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr
      ⟨((mem_columnRows G q).mp hi).symm,((mem_columnRows G q).mp hj).symm⟩)
  refine (card_le_card sub).trans ?_
  rw [Set.toFinset_card]
  exact codegree_bound G (by decide) hf ne

private def exceptions :=
  (univ.filter fun i => (q:ℤ) ≤ 64 * delta G q i) ∪
    (univ.filter fun i => q ≤ 64 * (G.neighborFinset i ∩ (R G q)ᶜ).card)

private theorem exceptions_card (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q:ℤ)) (many : 64*q ≤ (C G q).card) :
    (exceptions G q).card ≤ 1000000000000000000 := by
  let D := univ.filter fun i => (q:ℤ) ≤ 64 * delta G q i
  let Z := (R G q)ᶜ
  let E := univ.filter fun i => q ≤ 64 * (G.neighborFinset i ∩ Z).card
  have hp : 0 < q := by omega
  have hD : D.card ≤ 128 := by
    have le : (D.card:ℤ)*q ≤ 64 * W G q := by
      rw [← nsmul_eq_mul,← sum_const,← sum_delta]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg (s := D) (f := delta G q)
          (fun i => delta_nonneg cap i)) (by decide : (0:ℤ) ≤ 64))
      rw [mul_sum]
      exact sum_le_sum fun _ h => (mem_filter.mp h).2
    apply le_of_mul_le_mul_right _ hp
    zify
    omega
  have hE : E.card ≤ 4096 * 5000000 * 5000002 := by
    have hz : Z.card ≤ 5000000*q := linear_complement G q hf hn cap hq hw many
    have hsum : Z.card+(q+1) ≤ 5000002*q := by omega
    have ht := Nat.mul_le_mul hz hsum
    have hfreq : E.card*q^2 ≤ 64^2*(Z.card^2 + (q+1)*Z.card) := frequency G q hf cap Z 64
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [ht,hfreq]
  exact (card_union_le D E).trans (by omega)

def exceptionalColumns (T : Finset (Fin n)) : Finset ↥T :=
  univ.filter fun i => (i:Fin n) ∈ (R G q)ᶜ ∧ (i:Fin n) ∈
    ((univ.filter fun j => (q:ℤ) ≤ 64 * delta G q j) ∪
      (univ.filter fun j => q ≤ 64 * (G.neighborFinset j ∩ (R G q)ᶜ).card))

theorem regular_delta {T : Finset (Fin n)} (sub : T ⊆ (R G q)ᶜ)
    (i : ↥T) (hi : i ∉ exceptionalColumns G q T) :
    64 * delta G q i < q := by
  exact lt_of_not_ge fun h => hi (mem_filter.mpr
    ⟨mem_univ _,sub i.prop,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)

theorem column_sizes (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q:ℤ))
    (many : 10000000000000000000*q ≤ (C G q).card)
    (T : Finset (Fin n)) (sub : T ⊆ (R G q)ᶜ) :
    (∀ i ∈ exceptionalColumns G q T,
      (exceptionalColumns G q T).card ≤ (columnRows G q i).card) ∧
    (∀ i ∉ exceptionalColumns G q T,
      19*q/20 + (exceptionalColumns G q T).card ≤ (columnRows G q i).card) := by
  have hB : (exceptionalColumns G q T).card ≤ 1000000000000000000 := by
    rw [← card_image_of_injective _ (Subtype.val_injective (p := fun i => i ∈ T))]
    refine le_trans (card_le_card ?_) (exceptions_card G q hf hn cap (by omega) hw (by omega))
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2.2
  constructor
  · intro i _
    rw [card_columnRows]
    exact hB.trans (uniform_support_of_many G q hf hn cap (by omega) (by omega) i)
  · intro i hi
    have hδ := regular_delta G q sub i hi
    have hout : 64*(G.neighborFinset i ∩ (R G q)ᶜ).card < q :=
      lt_of_not_ge fun h => hi (mem_filter.mpr
        ⟨mem_univ _,sub i.prop,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)
    have total : (G.neighborFinset i ∩ (R G q)ᶜ).card + (columnRows G q i).card =
        G.degree i := by
      rw [card_columnRows, show G.neighborFinset i ∩ (R G q)ᶜ =
        G.neighborFinset i \ R G q by ext; simp,card_sdiff_add_card_inter,
        SimpleGraph.card_neighborFinset_eq_degree]
    unfold delta at hδ
    omega

theorem rank_small (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q:ℤ))
    (many : 10000000000000000000*q ≤ (C G q).card)
    (T : Finset (Fin n)) (sub : T ⊆ (R G q)ᶜ) (sz : 4*T.card ≤ 7*q)
    (x : Fin n → ℝ) (zero : ∀ r ∈ R G q, ∑ i ∈ T with G.Adj r i, x i = 0) :
    ∀ i ∈ T, x i = 0 := by
  let A : Matrix ↥(R G q) ↥T ℝ := Matrix.of fun r i => if G.Adj r i then 1 else 0
  obtain ⟨check,large⟩ := column_sizes G q hf hn cap hq hw many T sub
  have gap : Fintype.card ↥T < 2*(19*q/20) := by rw [Fintype.card_coe]; omega
  have inj := rank_of_supports (fun i : ↥T => columnRows G q i) (exceptionalColumns G q T)
    (fun i j ne => column_overlap G q hf (fun e => ne (Subtype.ext e))) check large gap
    A (by intro r i; simp [A])
  have hz : A *ᵥ (fun i => x i) = 0 := by
    funext r
    simp only [A,mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul,Pi.zero_apply]
    have e := zero r r.prop
    rw [sum_filter] at e
    exact (sum_attach T (fun i => if G.Adj r i then x i else 0)).trans e
  have hx : (fun i : ↥T => x i) = 0 := inj (hz.trans (Matrix.mulVec_zero A).symm)
  intro i hi
  exact congrFun hx ⟨i,hi⟩

theorem no_X (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q:ℤ))
    (many : 10000000000000000000*q ≤ (C G q).card) :
    X G q = ∅ :=
  no_X_of_rank G q hf hn cap (by omega) (rank_small G q hf hn cap hq hw many)

#print axioms card_columnRows
#print axioms column_overlap
#print axioms regular_delta
#print axioms column_sizes
#print axioms rank_small
#print axioms no_X

end
end Erdos614.Odd.Plane
