module
public import OddLocalPlane
import all OddGraphIntegral

/-!
# A thin complete-row set at the plane order

After all missing high-high pairs disappear, the complement of R has
at most q−1 vertices. The degree and codegree bounds suffice to control
the exceptional columns without any lower bound on the number of
complete rows. In particular the completion would require more absolute
points than there are low vertices.
-/
public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Each low vertex has at least one neighbor in R. More precisely,
its degree exceeds the size of the complement of R. -/
private theorem thin_degree (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ (q:ℤ)-1)
    (hx : X G q = ∅) (i : ↥(L G q)) :
    (R G q)ᶜ.card + 1 ≤ G.degree i := by
  have loss : delta G q i - 1 ≤ profileS G q :=
    single_le_sum (f := fun j => delta G q j - 1)
      (fun _ hj => sub_nonneg.mpr (low_delta G q hj)) i.prop
  rw [profileS_eq G q cap,delta] at loss
  have split := (split_plane G q cap).2
  rw [hx,card_empty,add_zero] at split
  unfold L at split
  omega

private theorem column_split (i : Fin n) :
    (G.neighborFinset i ∩ (R G q)ᶜ).card + (columnRows G q i).card = G.degree i := by
  rw [card_columnRows,show G.neighborFinset i ∩ (R G q)ᶜ =
    G.neighborFinset i \ R G q by ext; simp,card_sdiff_add_card_inter,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- A second column can see at most as many vertices outside R as
the first column sees inside R. -/
private theorem cross_support (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ (q:ℤ)-1) (hx : X G q = ∅) (i j : ↥(L G q)) (ne : i ≠ j) :
    (G.neighborFinset j ∩ (R G q)ᶜ).card ≤ (columnRows G q i).card := by
  let A := G.neighborFinset i ∩ (R G q)ᶜ
  let D := G.neighborFinset j ∩ (R G q)ᶜ
  have sub : A ∩ D ⊆ (G.commonNeighbors i j).toFinset := by
    intro v hv
    obtain ⟨ha,hd⟩ := mem_inter.mp hv
    exact Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr
      ⟨(G.mem_neighborFinset i v).mp (mem_inter.mp ha).1,
        (G.mem_neighborFinset j v).mp (mem_inter.mp hd).1⟩)
  have overlap : (A ∩ D).card ≤ 1 := by
    refine (card_le_card sub).trans ?_
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) hf (fun h => ne (Subtype.ext h))
  have bound : (A ∪ D).card ≤ (R G q)ᶜ.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have eq := card_union_add_card_inter A D
  have size : A.card + (columnRows G q i).card = G.degree i := column_split G q i
  have deg := thin_degree G q cap hw hx i
  change D.card ≤ _
  omega

private def thinBad : Finset ↥(L G q) :=
  univ.filter fun i => q ≤ 64 * (G.neighborFinset i ∩ (R G q)ᶜ).card

private theorem thin_bad_size (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 1 ≤ q) (hw : W G q ≤ (q:ℤ)-1) (hx : X G q = ∅) :
    (thinBad G q).card ≤ 12288 := by
  let Z := (R G q)ᶜ
  let E := univ.filter fun i => q ≤ 64*(G.neighborFinset i ∩ Z).card
  have sub : (thinBad G q).image Subtype.val ⊆ E := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have size : Z.card ≤ q := by
    have := low_size G q cap
    have split := (split_plane G q cap).2
    rw [hx,card_empty,add_zero] at split
    unfold Z
    omega
  rw [← card_image_of_injective _ (Subtype.val_injective (p := fun i => i ∈ L G q))]
  refine (card_le_card sub).trans ?_
  have freq : E.card*q^2 ≤ 64^2*(Z.card^2+(q+1)*Z.card) := frequency G q hf cap Z 64
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < q from hq) 2)
  have prod := Nat.mul_le_mul size (show Z.card+(q+1) ≤ 3*q by omega)
  linarith only [prod,freq]

private theorem thin_sizes (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hq : 33554432 ≤ q) (hw : W G q ≤ (q:ℤ)-1) (hx : X G q = ∅)
    (sm : ∀ i, 1024 * delta G q i ≤ (q:ℤ)) :
    (∀ i ∈ thinBad G q, (thinBad G q).card ≤ (columnRows G q i).card) ∧
    (∀ i ∉ thinBad G q, 19*q/20 + (thinBad G q).card ≤ (columnRows G q i).card) := by
  have bad := thin_bad_size G q hf cap (by omega) hw hx
  constructor
  · intro i _
    by_cases large : 12288 ≤ (columnRows G q i).card
    · exact bad.trans large
    have alone : (thinBad G q).card ≤ 1 := by
      refine card_le_one.mpr ?_
      have only (j) (hj : j ∈ thinBad G q) : i = j := by
        by_contra ne
        have h := cross_support G q hf cap hw hx i j ne
        have b := (mem_filter.mp hj).2
        omega
      exact fun j hj k hk => (only j hj).symm.trans (only k hk)
    have deg := thin_degree G q cap hw hx i
    have split := column_split G q i
    have le : (G.neighborFinset i ∩ (R G q)ᶜ).card ≤ (R G q)ᶜ.card :=
      card_le_card inter_subset_right
    omega
  · intro i hi
    have out : 64 * (G.neighborFinset i ∩ (R G q)ᶜ).card < q :=
      lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have d := sm i
    have split := column_split G q i
    unfold delta at d
    omega

private theorem thin_correction (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 1000000000000000000000 ≤ q)
    (hw : W G q ≤ (q:ℤ)-1) (hc : 4194304 * (C G q).card ≤ n) (hx : X G q = ∅) :
    ∃ K : Matrix ↥(L G q) ↥(L G q) ℝ, CorrectionSpec G q K := by
  have sm := sparse_deficiency G q hf hn cap (by omega) (by omega) hc
  obtain ⟨test,size⟩ := thin_sizes G q hf cap (by omega) hw hx sm
  have hr : (128 : ℝ) ≤ q := by exact_mod_cast (show 128 ≤ q by omega)
  apply ExistsUnique.exists
  refine integer_correction (fun j : ↥(L G q) => columnRows G q j) (thinBad G q)
    (incidenceBlock G q) ?_ (missingBlock G q) (fun i : ↥(L G q) => (delta G q i : ℝ))
    (restricted_comm G q hf cap) (restricted_sums G q hf hn cap)
    ?_ test size
    (q := q) (w := 2*q) (loss := (q : ℝ)/40) (by linarith only [hr])
    ?_ (by linarith) (graph_gap G q cap hq (by omega)) ?_
  · intro r i
    simp [incidenceBlock]
  · intro i j ne
    exact column_overlap G q hf (fun e => ne (Subtype.ext e))
  · linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg q)]
  · intro i _
    have h := sm i
    exact ordinary_mass G q hf hn cap (by omega) i (by omega)

/-- A binary completion forces at least q+1 absolute points among
the low vertices, yet their number is at most W ≤ q−1. -/
theorem thin_contradiction (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 10^100 ≤ q)
    (hw : W G q ≤ (q:ℤ)-1) (hc : 4194304 * (C G q).card ≤ n)
    (odd : q%2=1) (hx : X G q = ∅)
    (inj : Function.Injective (incidenceBlock G q).mulVec) : False := by
  have big : 1000000000000000000000 ≤ q := le_trans (by decide) hq
  obtain ⟨K,hk⟩ := thin_correction G q hf hn cap big hw hc hx
  have tr : (q:ℝ)+1 ≤ ∑ i, K i i :=
    completed_trace_bound G q K hf hn cap hx inj hk (by omega) odd
  have entries := (correction_entries G q K (completed_binary G q K hf cap hx inj hk)).1
  have le (i : ↥(L G q)) (_hi : i ∈ univ) : K i i ≤ 1 := by
    rcases entries i i with e|e|e <;> linarith only [e]
  have out := tr.trans (sum_le_sum le)
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe] at out
  have many : q + 1 ≤ (L G q).card := by exact_mod_cast out
  have few := low_size G q cap
  omega

#print axioms thin_contradiction
end
end Erdos614.Odd.Plane
