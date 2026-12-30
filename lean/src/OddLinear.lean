module
public import OddDistribution
public import OddHeavy
public import OddPairWeight

/-!
# A uniform linear estimate for the exceptional high columns
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem small_complement (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (many : 64*q ≤ (C G q).card) :
    16 * ((R G q)ᶜ.card + (q+1)) ≤ q^2 := by
  have h := support_complement G q hf hn cap
  have lo := Nat.mul_le_mul_left (R G q)ᶜ.card many
  have hi : (R G q)ᶜ.card * 64 ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [lo,h,Nat.zero_le ((R G q)ᶜ.card * q), Nat.zero_le (q * (C G q).card)]
  nlinarith [Nat.mul_le_mul_right q hq]

theorem linear_complement (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 33554432 ≤ q)
    (hw : 33554432 * W G q ≤ 33554433 * (q : ℤ))
    (many : 64*q ≤ (C G q).card) :
    (R G q)ᶜ.card ≤ 5000000*q := by
  have hL := low_size G q cap
  have hsplit := (split_plane G q cap).2
  by_cases hc : n ≤ 4194304 * (C G q).card
  · have := X_of_dense G q hf hn cap hc
    omega
  have sm := sparse_deficiency G q hf hn cap hq hw (le_of_not_ge hc)
  let T := (H G q).filter fun i => (q:ℤ) ≤ 8*u G i
  let B := fun j => insert j (univ.filter fun i => U G i j = 1)
  let Z := (R G q)ᶜ
  let D := univ.filter fun i => q ≤ 2*(G.neighborFinset i ∩ Z).card
  have hT : T.card ≤ 8 := heavy_bound G q hf hn cap (by omega) (by omega) sm
  have hB : (T.biUnion B).card ≤ 24*q := by
    refine (card_biUnion_le_card_mul T B (3*q) ?_).trans ?_
    · intro j hj
      have mass := high_mass G q hf hn cap (mem_filter.mp hj).1
      have wt : ((univ.filter fun i => U G i j = 1).card:ℤ) ≤ u G j := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun i _ => ?_
        rw [U_symm G j i]
        have := U_nonneg G i j
        split <;> omega
      exact (card_insert_le _ _).trans (by omega)
    · linarith only [Nat.mul_le_mul_right q hT]
  have sub : X G q ⊆ T.biUnion B ∪ D := by
    intro i hi
    obtain ⟨ih,ir⟩ := mem_sdiff.mp hi
    have counter : ¬ ∀ j ∈ H G q, U G i j = 0 :=
      fun h => ir ((mem_R G q).mpr ⟨ih,h⟩)
    push Not at counter
    obtain ⟨j,jh,ne⟩ := counter
    have miss : U G i j = 1 := by
      simp only [U, Matrix.of_apply, Witness.miss] at ne ⊢
      omega
    by_cases it : i ∈ T
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,it,mem_insert_self _ _⟩)
    by_cases jt : j ∈ T
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,jt,
        mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,miss⟩)⟩)
    have il : 8*u G i < q := lt_of_not_ge fun h => it (mem_filter.mpr ⟨ih,h⟩)
    have jl : 8*u G j < q := lt_of_not_ge fun h => jt (mem_filter.mpr ⟨jh,h⟩)
    have bound := pair_weight G q hf hn cap ih jh miss
    have total : (G.neighborFinset i ∩ Z).card + (G.neighborFinset i ∩ R G q).card = q+1 := by
      rw [show G.neighborFinset i ∩ Z = G.neighborFinset i \ R G q by ext; simp [Z],
        card_sdiff_add_card_inter,SimpleGraph.card_neighborFinset_eq_degree,(mem_H G q).mp ih]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have hd : D.card * 4 ≤ Z.card := by
    have freq := frequency G q hf cap Z 2
    have sz : 16*(Z.card+(q+1)) ≤ q^2 := small_complement G q hf hn cap hq many
    apply le_of_mul_le_mul_right _ (show 0 < q^2 by exact pow_pos (by omega) 2)
    unfold D
    linarith only [freq,Nat.mul_le_mul_right Z.card sz]
  change (R G q)ᶜ.card ≥ D.card * 4 at hd
  omega

#print axioms small_complement
#print axioms linear_complement
end

end Erdos614.Odd.Plane
