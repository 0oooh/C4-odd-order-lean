module
public import OddNoRectangle
public import OddConflict
public import OddFarStart
public import OddFarCenter

/-!
# Extraction when the low set has almost 2q vertices
-/
@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

theorem large_light_set (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^12 ≤ q) (many : 10^12*q ≤ (completeRows G q).card)
    (far : 10^5*(2*q-(lowSet G q).card) ≤ q) :
    ∃ J : Finset (Fin n), q ≤ 1000*J.card ∧
      (∀ y ∈ J, G.degree y = q ∧ (highMiss G q y).card ≤ 1) ∧
      (∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z)) := by
  by_cases p : q ≤ 1000*(P G q).card
  · exact ⟨P G q,p,P_light G q free hn cap,P_disjoint free hn cap⟩
  obtain ⟨S,T,disj,hs,ht,dense⟩ := far_start G q free hn cap hw hq many far (by omega)
  exact light_select G q free hn (by omega) disj hs ht (far_row G q free hn cap hw hq many far) dense

theorem far_disjoint (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (hq : 10^12 ≤ q) (many : 10^12*q ≤ (completeRows G q).card)
    (far : 10^5*(2*q-(lowSet G q).card) ≤ q)
    {S J : Finset (Fin n)} (low : S ⊆ lowSet G q) (large : q ≤ S.card+1)
    (sub : J ⊆ S) (size : q ≤ 1000*J.card)
    (light : ∀ y ∈ J, (highMiss G q y).card ≤ 1) :
    ∀ y ∈ survivors G q S (q/10^9), ∀ z ∈ survivors G q S (q/10^9),
      y ≠ z → Disjoint (G.neighborSet y) (G.neighborSet z) := by
  intro y hy z hz ne
  by_contra share
  obtain ⟨V,T,high,out,height,length,rect⟩ :=
    conflict_rectangle_of_cut G q free hn cap hw (h := q/10^9) (by omega) (by omega)
      low large hy hz ne share
  have dj : Disjoint J T :=
    disjoint_left.mpr fun _ hj ht => (mem_sdiff.mp (out ht)).2 (sub hj)
  have lo : J ∪ T ⊆ lowSet G q := union_subset (sub.trans low) (out.trans sdiff_subset)
  obtain ⟨v,hv,w,hw',miss⟩ := rectangle_nonzero G q free hn cap hw hq many far high lo dj
    size light (Nat.mul_div_le q (10^9)) height length
  exact miss (rect v hv w hw')

theorem far_packing (free : Sparse G 2) (hn : n = q^2+q)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)-2)
    (hq : 10^12 ≤ q) (far : 10^5*(2*q-(lowSet G q).card) ≤ q)
    {A K : ℕ} (hk : 6007000000002 ≤ K)
    (enough : (A+K)*q ≤ (completeRows G q).card) :
    ∃ D, Packing G q K A D := by
  have many : 10^12*q ≤ (completeRows G q).card :=
    (Nat.mul_le_mul_right q (show 10^12 ≤ A+K by omega)).trans enough
  obtain ⟨J,size,light,disj⟩ := large_light_set G q free hn cap hw hq many far
  have w : W G q ≤ 2*(q:ℤ) := by omega
  obtain ⟨x,hx,sub,large,budget⟩ := far_center G q free hn hq cap w size light disj
  obtain ⟨dx,one⟩ := light x hx
  have low : selected G q x ⊆ lowSet G q :=
    fun _ hi => (mem_lowSet G q).mpr (selected_low G q dx hi)
  have hd := far_disjoint G q free hn cap w hq many far low large sub size (fun y hy => (light y hy).2)
  have hc : (A+6007000000000+2)*q ≤ (completeRows G q).card :=
    (Nat.mul_le_mul_right q (show A+6007000000000+2 ≤ A+K by omega)).trans enough
  have pack := light_packing G q free hn cap w dx one (K := 6007000000000) budget hc hd
  refine ⟨_,pack.disj,pack.low,?_,pack.covered⟩
  have := pack.many
  omega

#print axioms large_light_set
#print axioms far_disjoint
#print axioms far_packing
end Erdos614.Odd.Cover
