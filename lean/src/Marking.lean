module

public import Exchange

/-!
# Marking two neighbors and pruning vertices of degree at most one

The marked set is allowed to contain a prescribed set of vertices.
The resulting statement also works on the inner set of an overshoot
argument, where one or two attachment points must be retained.
-/

@[expose] public section
namespace Erdos614
open scoped Classical
open Finset
variable {n k : ℕ} (G : SimpleGraph (Fin n))

theorem countAt_filter (s : Finset (Fin n)) (x : Fin n) :
    countAt G s x = (s.filter (G.Adj x)).card := by
  unfold countAt
  rw [Finset.card_filter]

theorem countAt_mono {s t : Finset (Fin n)} (h : s ⊆ t) (x : Fin n) :
    countAt G s x ≤ countAt G t x := by
  rw [countAt_filter, countAt_filter]
  exact card_le_card (filter_subset_filter _ h)

theorem countAt_drop {s t : Finset (Fin n)} (h : s ⊆ t) (x : Fin n) :
    countAt G t x ≤ countAt G s x + (t.card - s.card) := by
  have h' : countAt G (t \ s) x ≤ (t \ s).card := by
    rw [countAt_filter]
    exact card_filter_le _ _
  rw [← card_sdiff_of_subset h]
  refine le_trans ?_ (Nat.add_le_add_left h' _)
  have hd : Disjoint s (t \ s) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hsum := sum_union hd (f := fun y => if G.Adj x y then 1 else 0)
  rw [union_sdiff_of_subset h] at hsum
  exact hsum.le

def Supported (s : Finset (Fin n)) : Prop :=
  ∀ x ∈ s, 2 ≤ countAt G s x

/-- Every set between the marked set and the host of the specified
size is supported. -/
theorem mark_neighbors {s p : Finset (Fin n)} {q : ℕ} (hp : p ⊆ s)
    (hs : Supported G s) (hq : q ≤ s.card)
    (hc : p.card + 2*(s.filter fun x => countAt G s x ≤ s.card-q+1).card ≤ q) :
    ∃ u, p ⊆ u ∧ u ⊆ s ∧ u.card = q ∧ Supported G u := by
  let L := s.filter fun x => countAt G s x ≤ s.card-q+1
  have chooseTwo (x : Fin n) : ∃ a : Finset (Fin n),
      a ⊆ s.filter (G.Adj x) ∧ (x ∈ L → a.card = 2) := by
    by_cases h : x ∈ L
    · have he := hs x (mem_filter.mp h).1
      rw [countAt_filter] at he
      obtain ⟨a,ha,ca⟩ := exists_subset_card_eq he
      exact ⟨a,ha,fun _ => ca⟩
    · exact ⟨∅,empty_subset _,fun hx => (h hx).elim⟩
  choose a ha using chooseTwo
  have hsmall : (p ∪ L.biUnion a).card ≤ q := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add_left card_biUnion_le _) ?_)
    have he : (∑ x ∈ L, (a x).card) = ∑ _x ∈ L, 2 := by
      exact sum_congr rfl fun x hx => (ha x).2 hx
    rw [he, sum_const, smul_eq_mul, mul_comm]
    exact hc
  have hsub : p ∪ L.biUnion a ⊆ s := by
    refine union_subset hp ?_
    intro y hy
    obtain ⟨x,_,hy⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp ((ha x).1 hy)).1
  obtain ⟨u,hmu,hus,cu⟩ := exists_subsuperset_card_eq hsub hsmall hq
  refine ⟨u,subset_union_left.trans hmu,hus,cu,?_⟩
  intro x hx
  by_cases h : countAt G s x ≤ s.card-q+1
  · have hL : x ∈ L := mem_filter.mpr ⟨hus hx,h⟩
    rw [countAt_filter, ← (ha x).2 hL]
    refine card_le_card fun y hy => mem_filter.mpr ⟨?_,(mem_filter.mp ((ha x).1 hy)).2⟩
    exact hmu (mem_union_right _ (mem_biUnion.mpr ⟨x,hL,hy⟩))
  · have := countAt_drop G hus x
    omega

theorem mass_cap (s : Finset (Fin n)) : mass G s ≤ 2 * s.card.choose 2 := by
  rw [mass_eq_twice]
  exact Nat.mul_le_mul_left _ (by
    simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two
      (G := G.induce (s : Set (Fin n)))))

theorem mass_univ : mass G univ = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold mass
  apply sum_congr rfl
  intro x _
  rw [countAt_filter,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]

/-- Charging every edge incident to a selected vertex at that endpoint
can only overestimate the total, since internal edges can be charged twice. -/
theorem mass_cut {s a : Finset (Fin n)} (ha : a ⊆ s) :
    mass G s + mass G a = mass G (s \ a) + 2 * ∑ x ∈ a, countAt G s x := by
  have hd : Disjoint (s \ a) a := by
    exact disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hb).2 hc
  have h := mass_union G _ _ hd
  rw [sdiff_union_of_subset ha] at h
  have e (x : Fin n) : countAt G s x = countAt G (s \ a) x + countAt G a x := by
    have he := sum_union hd (f := fun y => if G.Adj x y then 1 else 0)
    rw [sdiff_union_of_subset ha] at he
    exact he
  have hs : ∑ x ∈ a, countAt G s x =
      (∑ x ∈ a, countAt G (s \ a) x) + mass G a := by
    simp_rw [e]
    rw [sum_add_distrib]
    rfl
  omega

theorem mass_low {s a : Finset (Fin n)} {d : ℕ} (ha : a ⊆ s)
    (hd : ∀ x ∈ a, countAt G s x ≤ d) :
    mass G s ≤ 2 * ((s.card - a.card).choose 2 + a.card * d) := by
  have h := mass_cut G ha
  have hp := mass_cap G (s \ a)
  rw [card_sdiff_of_subset ha] at hp
  have he : ∑ x ∈ a, countAt G s x ≤ ∑ _x ∈ a, d := sum_le_sum hd
  rw [sum_const,smul_eq_mul] at he
  omega

/-- Absence of an admissible trimming forces many low degree vertices. -/
theorem marking_bound {s p : Finset (Fin n)} {q r : ℕ} (hp : p ⊆ s)
    (hs : Supported G s) (hq : q ≤ s.card) (hr : 2*r+p.card ≤ q+2)
    (h : ∀ u, p ⊆ u → u ⊆ s → u.card = q → ¬ Supported G u) :
    mass G s ≤ 2 * ((s.card-r).choose 2 + r * (s.card-q+1)) := by
  let L := s.filter fun x => countAt G s x ≤ s.card-q+1
  have hl : r ≤ L.card := by
    by_contra! hl
    obtain ⟨u,hu,hu',cu,hgu⟩ := mark_neighbors G hp hs hq (by change p.card + 2*L.card ≤ q; omega)
    exact h u hu hu' cu hgu
  obtain ⟨a,ha,ca⟩ := exists_subset_card_eq hl
  have he := mass_low G (ha.trans (filter_subset _ _))
    (d := s.card-q+1) (fun _ hx => (mem_filter.mp (ha hx)).2)
  rwa [ca] at he

#print axioms Erdos614.mark_neighbors
#print axioms Erdos614.mass_cut
#print axioms Erdos614.marking_bound
end Erdos614
