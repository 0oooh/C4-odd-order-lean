module
public import OddSmallConflict
public import OddSmallEnlarge

/-!
# Disjointness in the enlarged light block
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem low_room (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (near : 2*q ≤ (ones G q).card + 10^29) (v : Fin n) :
    sigma G q v ≤ ((G.neighborFinset v ∩ lowSet G q).card:ℤ) + 10^29 := by
  let N := G.neighborFinset v
  let L := lowSet G q
  have extra : (∑ i ∈ N ∩ L, (delta G q i - 1)) ≤ profileS G q :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i hi _ => sub_nonneg.mpr (low_delta G q hi))
  have eq : (∑ i ∈ N ∩ L, delta G q i) = sigma G q v := by
    refine sum_subset inter_subset_left ?_
    intro i hi no
    have out : i ∈ (lowSet G q)ᶜ := mem_compl.mpr (fun h => no (mem_inter.mpr ⟨hi,h⟩))
    unfold delta
    rw [outside_low G q cap out]
    omega
  have n1 : (ones G q).card ≤ (lowSet G q).card := card_filter_le _ _
  rw [sum_sub_distrib,eq,sum_const,nsmul_eq_mul,mul_one,profileS_eq G q cap] at extra
  change sigma G q v ≤ ((N ∩ L).card:ℤ) + 10^29
  omega

theorem outside_room {T S : Finset (Fin n)} (tlow : T ⊆ lowSet G q)
    (dj : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → Disjoint (G.neighborSet x) (G.neighborSet z))
    (sub : S ⊆ T) (v : Fin n) :
    (lowSet G q \ (G.neighborFinset v ∪ S)).card +
      (G.neighborFinset v ∩ lowSet G q).card + S.card ≤ (lowSet G q).card + 1 := by
  let N := G.neighborFinset v
  let L := lowSet G q
  have overlap : (N ∩ L ∩ S).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left sub)).trans (meet_once G dj v)
  have le := card_union_add_card_inter (N ∩ L) S
  have room := card_sdiff_add_card_eq_card (union_subset
    (show N ∩ L ⊆ L from inter_subset_right) (sub.trans tlow))
  have eq : L \ (N ∩ L ∪ S) = L \ (N ∪ S) := by
    ext i
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [eq] at room
  change (L \ (N ∪ S)).card + (N ∩ L).card + S.card ≤ L.card + 1
  omega

def enlarged (T : Finset (Fin n)) :=
  (lowSet G q).filter fun w => 9*q ≤ 10*missIn G T w

theorem conflict_core (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card + 10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (dj : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → Disjoint (G.neighborSet x) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q)
    {w z v} (wh : w ∈ enlarged G q T) (zh : z ∈ enlarged G q T)
    (ne : w ≠ z) (wv : G.Adj w v) (zv : G.Adj z v) :
    w ∈ core G q (10^29) := by
  have budget := miss_budget G q free hn cap hw near one dj size upper v
  have tw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr wv.symm
  have tz := mem_erase.mpr ⟨ne.symm,(G.mem_neighborFinset v z).mpr zv.symm⟩
  rw [← add_sum_erase _ _ tw] at budget
  have paid := single_le_sum (f := fun x => (missIn G T x:ℤ))
    (fun i _ => Int.natCast_nonneg _) tz
  have cost := low_room G q cap hw near v
  have tsub : T ⊆ lowSet G q := by
    intro i hi
    have := one i hi
    rw [mem_lowSet]
    unfold delta at this
    omega
  have a := outside_room G q tsub dj (Subset.refl T) v
  have b := outside_room G q tsub dj (filter_subset (fun i => U G w i = 1) T) v
  have num := shared_count G q free cap dj wv
  have weight := delta_near G q cap hw near w
  unfold delta at weight
  have lows := (coverage_costs G q free hn cap hw).2.1
  obtain ⟨lh,many⟩ := mem_filter.mp wh
  have := (mem_filter.mp zh).2
  refine (mem_core G q).mpr ⟨lh,?_⟩
  unfold missIn at *
  omega

theorem enlarged_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^100 ≤ q) (near : 2*q ≤ (ones G q).card + 10^29)
    {T : Finset (Fin n)} (one : ∀ x ∈ T, delta G q x = 1)
    (dj : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → Disjoint (G.neighborSet x) (G.neighborSet z))
    (size : q ≤ T.card + 10^36) (upper : T.card ≤ q) :
    ∀ w ∈ enlarged G q T, ∀ z ∈ enlarged G q T, w ≠ z →
      Disjoint (G.neighborSet w) (G.neighborSet z) := by
  intro w wh z zh ne
  refine Set.disjoint_left.mpr fun v wv zv => ?_
  have cx := conflict_core G q free hn cap hw hq near one dj size upper (v := v) wh zh ne wv zv
  have cz := conflict_core G q free hn cap hw hq near one dj size upper (v := v) zh wh ne.symm zv wv
  have cd := core_disjoint G q free hn (m := 10^29) (by decide)
    (by intro i; have := delta_near G q cap hw near i; omega)
  exact Set.disjoint_left.mp (cd w cx z cz ne) wv zv

#print axioms low_room
#print axioms outside_room
#print axioms conflict_core
#print axioms enlarged_disjoint
end
end Erdos614.Odd.Small
