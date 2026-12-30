module

public import FormalConjecturesUtil

/-!
# The complementary condition and a densest-set exchange for Erdős 614

The first equivalence uses the same induced-degree expression as the
formal-conjectures statement. No conjectural value for the answer is imported.
-/

@[expose] public section
namespace Erdos614
open scoped Classical
open Finset

variable {n k : ℕ} (G : SimpleGraph (Fin n))

/-- The condition on the complement, stated directly on induced graphs. -/
def Sparse (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.card = k+2 →
    ∃ v : (s : Set (Fin n)), (G.induce (s : Set (Fin n))).degree v ≤ 1

private lemma compl_induced (s : Finset (Fin n)) :
    Gᶜ.induce (s : Set (Fin n)) = (G.induce (s : Set (Fin n)))ᶜ := by
  ext a b
  change ((a.val ≠ b.val ∧ ¬ G.Adj a.val b.val) ↔ (a ≠ b ∧ ¬ G.Adj a.val b.val))
  rw [Ne, Ne, Subtype.ext_iff]

private lemma transfer {V : Type} (A B : SimpleGraph V) (h : A = B) (v : V)
    [a : Fintype (A.neighborSet v)] [b : Fintype (B.neighborSet v)] :
    A.degree v = B.degree v := by
  subst B
  have e : a = b := Subsingleton.elim _ _
  subst b
  rfl

theorem complement_iff :
    (∀ s : Finset (Fin n), s.card = k+2 →
      ∃ v : (s : Set (Fin n)), k ≤ (G.induce (s : Set (Fin n))).degree v) ↔
    Sparse Gᶜ k := by
  unfold Sparse
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  apply exists_congr
  intro v
  have hd := transfer _ _ (compl_induced G s) v
  rw [SimpleGraph.degree_compl] at hd
  refine (show k ≤ (G.induce (s : Set (Fin n))).degree v ↔
    (Gᶜ.induce (s : Set (Fin n))).degree v ≤ 1 from ?_).trans ?_
  case refine_2 =>
    apply iff_of_eq
    congr 2
    exact Subsingleton.elim _ _
  have h : Fintype.card (s : Set (Fin n)) = k + 2 := by simpa using hs
  omega

/-- Count neighbors in s, whether or not x belongs to s. -/
noncomputable def countAt (s : Finset (Fin n)) (x : Fin n) : ℕ :=
  ∑ y ∈ s, if G.Adj x y then 1 else 0

/-- Twice the number of edges internal to s. -/
noncomputable def mass (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, countAt G s x

theorem degree_eq_countAt (s : Finset (Fin n)) (v : (s : Set (Fin n))) :
    (G.induce (s : Set (Fin n))).degree v = countAt G s v := by
  rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,Finset.card_filter]
  change (∑ w : (s : Set (Fin n)), if G.Adj v.val w.val then 1 else 0) = _
  exact Finset.sum_attach s (fun w => if G.Adj v.val w then 1 else 0)

theorem mass_eq_twice (s : Finset (Fin n)) :
    mass G s = 2 * (G.induce (s : Set (Fin n))).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_eq_countAt]
  exact (Finset.sum_attach s (countAt G s)).symm

theorem countAt_self (s : Finset (Fin n)) (x : Fin n) (hx : x ∉ s) :
    countAt G (insert x s) x = countAt G s x := by
  simp [countAt,Finset.sum_insert hx]

theorem mass_insert (s : Finset (Fin n)) (x : Fin n) (hx : x ∉ s) :
    mass G (insert x s) = mass G s + 2 * countAt G s x := by
  unfold mass
  rw [Finset.sum_insert hx,countAt_self G s x hx]
  have e (y : Fin n) : countAt G (insert x s) y =
      countAt G s y + (if G.Adj x y then 1 else 0) := by
    unfold countAt
    rw [Finset.sum_insert hx,add_comm]
    simp only [G.adj_comm y x]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  unfold countAt
  omega

/-- Among sets of size k+1 inside a host, choose one with most edges.
Each other host vertex has at most one neighbor in it. -/
theorem densest_attachment (hG : Sparse G k)
    (host s : Finset (Fin n)) (hs : s ⊆ host) (hc : s.card = k+1)
    (hmax : ∀ t : Finset (Fin n), t ⊆ host → t.card = k+1 →
      (G.induce (t : Set (Fin n))).edgeFinset.card ≤
      (G.induce (s : Set (Fin n))).edgeFinset.card)
    (x : Fin n) (hx : x ∈ host) (hn : x ∉ s) : countAt G s x ≤ 1 := by
  let u := insert x s
  have hu : u.card = k+2 := by unfold u; rw [card_insert_of_notMem hn,hc]
  obtain ⟨v,hv⟩ := hG u hu
  rw [degree_eq_countAt] at hv
  have vm : v.val ∈ u := v.prop
  let t := u.erase v.val
  have ht : t ⊆ host := (erase_subset _ _).trans (insert_subset hx hs)
  have ct : t.card = k+1 := by unfold t; rw [card_erase_of_mem vm,hu]; omega
  have hm := Nat.mul_le_mul_left 2 (hmax t ht ct)
  rw [← mass_eq_twice, ← mass_eq_twice] at hm
  have vt : v.val ∉ t := notMem_erase _ _
  have vu : insert v.val t = u := insert_erase vm
  have hv' := countAt_self G t v.val vt
  rw [vu] at hv'
  have e := mass_insert G t v.val vt
  rw [vu] at e
  have ex : mass G u = mass G s + 2 * countAt G s x := mass_insert G s x hn
  omega

lemma mass_union (s t : Finset (Fin n)) (hd : Disjoint s t) :
    mass G (s ∪ t) = mass G s + mass G t + 2 * ∑ x ∈ t, countAt G s x := by
  have hs (x : Fin n) : countAt G (s ∪ t) x = countAt G s x + countAt G t x :=
    Finset.sum_union hd
  have he : ∑ x ∈ s, countAt G t x = ∑ x ∈ t, countAt G s x := by
    unfold countAt
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [G.adj_comm]
  unfold mass
  rw [Finset.sum_union hd]
  simp_rw [hs,Finset.sum_add_distrib,he]
  omega

/-- Peeling a densest block charges at most one edge per remaining vertex. -/
theorem peel (hG : Sparse G k)
    (host s : Finset (Fin n)) (hs : s ⊆ host) (hc : s.card = k+1)
    (hmax : ∀ t : Finset (Fin n), t ⊆ host → t.card = k+1 →
      (G.induce (t : Set (Fin n))).edgeFinset.card ≤
      (G.induce (s : Set (Fin n))).edgeFinset.card) :
    (G.induce (host : Set (Fin n))).edgeFinset.card ≤
      (G.induce (s : Set (Fin n))).edgeFinset.card +
      (G.induce (↑(host \ s) : Set (Fin n))).edgeFinset.card + (host \ s).card := by
  have hx : ∑ x ∈ host \ s, countAt G s x ≤ ∑ _x ∈ host \ s, 1 := by
    apply Finset.sum_le_sum
    intro x h
    obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp h
    exact densest_attachment G hG host s hs hc hmax x hh hn
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hx
  have h := mass_union G s (host \ s) (by
    exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  rw [Finset.union_sdiff_of_subset hs, mass_eq_twice, mass_eq_twice, mass_eq_twice] at h
  omega

/-- Passing to the complement subtracts the edge count from n choose two. -/
theorem complement_edges :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  have h := Finset.card_union_add_card_inter G.edgeFinset Gᶜ.edgeFinset
  rw [← SimpleGraph.edgeFinset_sup, ← SimpleGraph.edgeFinset_inf] at h
  have he : (G ⊔ Gᶜ).edgeFinset.card = n.choose 2 := by
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n) using 2
    · exact SimpleGraph.edgeFinset_inj.mpr sup_compl_eq_top
    · simp
  have hz : (G ⊓ Gᶜ).edgeFinset = ∅ := SimpleGraph.edgeFinset_eq_empty.mpr inf_compl_eq_bot
  rw [he,hz,Finset.card_empty,add_zero] at h
  exact h.symm

/-- Any sharp upper bound for admissible complements gives the corresponding
minimum in the literal induced-degree problem. -/
theorem minimum_of_maximum {m : ℕ}
    (h : IsGreatest {e : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeFinset.card = e ∧ Sparse H k} m) :
    IsLeast {e : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeFinset.card = e ∧
      ∀ s : Finset (Fin n), s.card = k+2 →
        ∃ v : (s : Set (Fin n)), k ≤ (H.induce (s : Set (Fin n))).degree v}
      (n.choose 2 - m) := by
  constructor
  · obtain ⟨H,e,hH⟩ := h.1
    refine ⟨Hᶜ,?_,(complement_iff Hᶜ).mpr (by simpa)⟩
    have hc := complement_edges H
    rw [e] at hc
    convert (show Hᶜ.edgeFinset.card = n.choose 2 - m by omega) using 2
    congr 1
    exact Subsingleton.elim _ _
  · rintro _ ⟨H,rfl,hH⟩
    have hc := complement_edges H
    have hb : Hᶜ.edgeFinset.card ≤ m := h.2 ⟨Hᶜ,by congr 2; exact Subsingleton.elim _ _,
      (complement_iff H).mp hH⟩
    omega

private lemma countAt_from_three {a s u : Finset (Fin n)} (ha : a.card = 3)
    (has : a ⊆ s) (hau : a ⊆ u) (hs : G.IsClique (s : Set (Fin n)))
    (x : Fin n) (hx : x ∈ s) : 2 ≤ countAt G u x := by
  have he : (a.erase x).card ≥ 2 := by
    by_cases h : x ∈ a
    · rw [card_erase_of_mem h,ha]
    · rw [erase_eq_of_notMem h,ha]; decide
  unfold countAt
  rw [← Finset.card_filter]
  refine he.trans (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨hne,hm⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨hau hm,hs hx (has hm) hne.symm⟩

/-- Even without extremality, an admissible complement contains at most
one clique of order k+1 when k ≥ 4. -/
theorem unique_clique (hk : 4 ≤ k) (hG : Sparse G k)
    (s t : Finset (Fin n)) (hs : s.card = k+1) (ht : t.card = k+1)
    (cs : G.IsClique (s : Set (Fin n))) (ct : G.IsClique (t : Set (Fin n))) :
    s = t := by
  by_contra hne
  have hbig : k+2 ≤ (s ∪ t).card := by
    have hsub : s ⊂ s ∪ t := by
      refine ⟨subset_union_left,fun h => hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (subset_union_right.trans h) (by omega)).symm
    have := card_lt_card hsub
    omega
  obtain ⟨a,ha,ca⟩ := exists_subset_card_eq (show 3 ≤ s.card by omega)
  obtain ⟨b,hb,cb⟩ := exists_subset_card_eq (show 3 ≤ t.card by omega)
  have hsmall : (a ∪ b).card ≤ k+2 := (card_union_le a b).trans (by omega)
  obtain ⟨u,hsub,hu,cu⟩ := exists_subsuperset_card_eq (union_subset_union ha hb) hsmall hbig
  obtain ⟨x,hx⟩ := hG u cu
  rw [degree_eq_countAt] at hx
  have h : 2 ≤ countAt G u x.val := by
    rcases mem_union.mp (hu x.prop) with h|h
    · exact countAt_from_three G ca ha (subset_union_left.trans hsub) cs _ h
    · exact countAt_from_three G cb hb (subset_union_right.trans hsub) ct _ h
  omega

#print axioms Erdos614.unique_clique
#print axioms Erdos614.complement_edges
#print axioms Erdos614.minimum_of_maximum
#print axioms Erdos614.peel
#print axioms Erdos614.complement_iff
#print axioms Erdos614.degree_eq_countAt
#print axioms Erdos614.mass_eq_twice
#print axioms Erdos614.densest_attachment
end Erdos614
