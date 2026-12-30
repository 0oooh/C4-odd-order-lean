module

public import OddCap

/-!
# Deleting a low vertex at plane order

Any excess over the plane-order bound survives deletion of a vertex of
degree at most q as a strict violation of the one-deletion bound.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open scoped Classical

/-- Each excessive vertex has degree q+2 and sees every low vertex. -/
theorem after_delete {q : ℕ} (G : SimpleGraph (Fin (q^2+q+1)))
    (hf : Sparse G 2) (odd : q%2 = 1) (hq : 65536 ≤ q)
    (he : q*(q+1)^2 < 2*G.edgeFinset.card)
    (x : Fin (q^2+q+1)) (low : G.degree x ≤ q)
    (v : Fin (q^2+q+1)) (high : q+1 < G.degree v) :
    G.degree v = q+2 ∧ G.Adj v x := by
  let f := Equiv.swap (0 : Fin (q^2+q+1)) x
  obtain ⟨H,S,eq⟩ := extendVertex_surjective (G.comap f)
  let e : SimpleGraph.Iso (extendVertex H S) G := {
    toEquiv := f
    map_rel_iff' := by intro a b; rw [eq]; rfl }
  have ex : e 0 = x := Equiv.swap_apply_left 0 x
  have hs : Sparse (extendVertex H S) 2 :=
    (sparse_two_iff _).mpr ((SimpleGraph.free_congr_right e).mpr ((sparse_two_iff G).mp hf))
  have old := ((sparse_extendVertex_iff H 2 S).mp hs).1
  have edges := (extendVertex_edges H S).symm.trans e.card_edgeFinset_eq
  have cost := e.degree_eq 0
  rw [ex, new_degree] at cost
  have cap := odd_degree_cap H q old rfl odd hq (by omega)
  obtain ⟨w,rfl⟩ := e.surjective v
  cases w using Fin.cases with
  | zero => rw [ex] at high; omega
  | succ i =>
    have deg := e.degree_eq i.succ
    rw [old_degree] at deg
    have := cap i
    have mem : i ∈ S := by
      by_contra h
      rw [ite_eq_right h] at deg
      omega
    rw [ite_eq_left mem] at deg
    refine ⟨by omega, ?_⟩
    rw [← ex]
    exact (e.map_rel_iff.mpr ((extendVertex_zero H S i).mpr mem)).symm

#print axioms after_delete

end Erdos614.Odd.Plane
