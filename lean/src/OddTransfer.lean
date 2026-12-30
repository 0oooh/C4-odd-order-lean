module
public import Adjoin
public import FourCycle

/-!
# The last extension in the odd-order argument

A vertex c is counted when it has full degree and has a common neighbor
with every other vertex. Adding a new vertex preserves this condition on
each such old vertex covered by the selected low vertices.

This module isolates the hypotheses of Sections 2–4. In particular, the
existence of the required large packing and the degree conclusion at the
plane order are explicit hypotheses, not asserted theorems.
-/
@[expose] public section
namespace Erdos614.Odd
open Finset SimpleGraph
open scoped Classical
variable {n q : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))

noncomputable def completeRows (G : SimpleGraph (Fin n)) (q : ℕ) : Finset (Fin n) :=
  univ.filter fun x => G.degree x = q+1 ∧
    ∀ y, x ≠ y → ∃ z, G.Adj x z ∧ G.Adj y z

theorem new_degree : (extendVertex G D).degree 0 = D.card := by
  have e : (extendVertex G D).neighborFinset 0 = D.image Fin.succ := by
    ext y
    cases y using Fin.cases <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, card_image_of_injective _ (Fin.succ_injective n)]

theorem old_degree (x : Fin n) :
    (extendVertex G D).degree x.succ = G.degree x + if x ∈ D then 1 else 0 := by
  let T := (G.neighborFinset x).image Fin.succ
  have ht : T.card = G.degree x := by
    unfold T
    rw [card_image_of_injective _ (Fin.succ_injective n),
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : x ∈ D
  · have e : (extendVertex G D).neighborFinset x.succ = insert 0 T := by
      ext y
      cases y using Fin.cases with
      | zero => simp [SimpleGraph.adj_comm _ x.succ, hx]
      | succ y => simp [T]
    rw [e,card_insert_of_notMem (by simp [T]),ht,ite_eq_left hx]
  have e : (extendVertex G D).neighborFinset x.succ = T := by
    ext y
    cases y using Fin.cases with
    | zero => simp [T,SimpleGraph.adj_comm _ x.succ,hx]
    | succ y => simp [T]
  rw [e,ht,ite_eq_right hx,add_zero]

theorem preserve_rows (low : ∀ x ∈ D, G.degree x ≤ q) :
    ((completeRows G q).filter fun x => ∃ u ∈ D, G.Adj x u).card ≤
      (completeRows (extendVertex G D) q).card := by
  rw [← card_image_of_injective _ (Fin.succ_injective n)]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hc,u,hu,hxu⟩ := mem_filter.mp hx
  obtain ⟨deg,all⟩ := (mem_filter.mp hc).2
  have notin : x ∉ D := by
    intro h
    have := low x h
    omega
  refine mem_filter.mpr ⟨mem_univ _,by rw [old_degree,ite_eq_right notin,deg,add_zero],?_⟩
  intro v hne
  cases v using Fin.cases with
  | zero => exact ⟨u.succ,(extendVertex_succ G D _ _).mpr hxu,(extendVertex_zero G D _).mpr hu⟩
  | succ v =>
    obtain ⟨w,e,f⟩ := all v (by rintro rfl; contradiction)
    exact ⟨w.succ,(extendVertex_succ G D _ _).mpr e,(extendVertex_succ G D _ _).mpr f⟩

#print axioms Erdos614.Odd.new_degree
#print axioms Erdos614.Odd.old_degree
#print axioms Erdos614.Odd.preserve_rows

/-- Section 3 must supply an extension set satisfying these four tests.
The last test counts only rows retained after extension. -/
structure Packing (G : SimpleGraph (Fin n)) (q B L : ℕ) (D : Finset (Fin n)) : Prop where
  disj : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (G.neighborSet x) (G.neighborSet y)
  low : ∀ x ∈ D, G.degree x ≤ q
  many : q ≤ D.card+B
  covered : L*q ≤ ((completeRows G q).filter fun x => ∃ u ∈ D, G.Adj x u).card

/-- Section 4's conclusion at bounded edge deficiency. -/
def PlaneMin (q B L : ℕ) : Prop :=
  ∀ (F : SimpleGraph (Fin (q^2+q+1))) (b : ℕ), Sparse F 2 →
    (∀ x, F.degree x ≤ q+1) → L*q ≤ (completeRows F q).card →
    b ≤ B → 2*F.edgeFinset.card + 2*b = q*(q+1)^2 → ∀ x, q ≤ F.degree x + b

def PlaneBound (q : ℕ) : Prop :=
  ∀ F : SimpleGraph (Fin (q^2+q+1)), Sparse F 2 → 2*F.edgeFinset.card ≤ q*(q+1)^2

theorem plane_parity (q : ℕ) : 2 ∣ q*(q+1)^2 := by
  have h : 2 ∣ q*(q+1) := by
    rcases Nat.mod_two_eq_zero_or_one q with e|e
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  rw [pow_two,← mul_assoc]
  exact dvd_mul_of_dvd_left h _

/-- Transfer the degree conclusion at the plane order back to the
one-deletion order. The hypotheses are local at q and may use arbitrary
thresholds B,L. -/
theorem transfer {q B L : ℕ} (bound : PlaneBound q) (hm : PlaneMin q B L)
    {G : SimpleGraph (Fin (q^2+q))} (free : Sparse G 2)
    (cap : ∀ x, G.degree x ≤ q+1)
    {D : Finset (Fin (q^2+q))} (pack : Packing G q B L D) :
    2*G.edgeFinset.card + 2*q ≤ q*(q+1)^2 := by
  have hf := (sparse_extendVertex_iff G 2 D).mpr
    ⟨free,(trace_two_disjoint_iff G D).mpr pack.disj⟩
  have he := bound _ hf
  have eq := extendVertex_edges G D
  obtain ⟨m,em⟩ := plane_parity q
  let b := m - (extendVertex G D).edgeFinset.card
  have eb : 2*(extendVertex G D).edgeFinset.card+2*b = q*(q+1)^2 := by
    unfold b
    omega
  by_contra! high
  have hb : b ≤ B := by have := pack.many; omega
  have hc : ∀ x, (extendVertex G D).degree x ≤ q+1 := by
    intro x
    cases x using Fin.cases with
    | zero => rw [new_degree]; omega
    | succ x =>
      rw [old_degree]
      split
      · exact Nat.add_le_add_right (pack.low _ (by assumption)) 1
      · rw [add_zero]; exact cap _
  have kept := pack.covered.trans (preserve_rows G D pack.low)
  have need := hm _ b hf hc kept hb eb 0
  rw [new_degree] at need
  omega

#print axioms Erdos614.Odd.plane_parity
#print axioms Erdos614.Odd.transfer

end Erdos614.Odd
