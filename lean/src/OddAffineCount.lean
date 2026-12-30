module

public import OddAffine

/-!
# Edge count for the affine polarity graph

The affine row at (x,y) starts with one point in every column and one
vertex at infinity. Exactly one row per column loses a loop in odd
characteristic. Each vertex at infinity sees its entire column.
-/

@[expose] public section
namespace Erdos614.Affine
open Finset Sum
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

theorem infinity_degree (a : K) :
    (graph K).degree (inr a) = Fintype.card K := by
  let f : K → Vertex K := fun y => inl (a,y)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (inl.inj h)).2
  have he : (graph K).neighborFinset (inr a) = univ.image f := by
    ext v
    rcases v with ⟨x,y⟩ | b
    · simp [f, eq_comm]
    · simp [f]
  rw [SimpleGraph.degree,he,card_image_of_injective _ hf,card_univ]

theorem affine_degree [NeZero (2:K)] (x y : K) :
    (graph K).degree (inl (x,y)) + (if y = x*x/2 then 1 else 0) =
      Fintype.card K + 1 := by
  let f : K → Vertex K := fun u => inl (u,x*u-y)
  let S := insert (inr x) (univ.image f)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (inl.inj h)).1
  have hc : S.card = Fintype.card K + 1 := by
    have out : inr x ∉ univ.image f := by simp [f]
    rw [show S = insert (inr x) (univ.image f) from rfl,card_insert_of_notMem out,
      card_image_of_injective _ hf, card_univ]
  have mem (u v : K) : inl (u,v) ∈ S ↔ x*u = y+v := by
    simp [S,f,sub_eq_iff_eq_add']
  have he : (graph K).neighborFinset (inl (x,y)) = S.erase (inl (x,y)) := by
    ext v
    rcases v with ⟨u,v⟩ | b
    · rw [SimpleGraph.mem_neighborFinset, adj_ll, mem_erase, mem, ne_comm]
      simp
    · simp [S,f,eq_comm]
  have diag : inl (x,y) ∈ S ↔ y = x*x/2 := by
    rw [mem, eq_div_iff (NeZero.ne (2:K)), mul_two,eq_comm]
  rw [SimpleGraph.degree, he, ← hc]
  by_cases h : y = x*x/2
  · rw [ite_eq_left h]
    exact card_erase_add_one (diag.mpr h)
  · rw [ite_eq_right h, add_zero, erase_eq_of_notMem (mt diag.mp h)]

theorem edges (K : Type) [Field K] [Fintype K] [NeZero (2:K)] :
    2*(graph K).edgeFinset.card + 2*Fintype.card K =
      Fintype.card K * (Fintype.card K + 1)^2 := by
  have row (x : K) : (∑ y : K, (graph K).degree (inl (x,y))) + 1 =
      Fintype.card K * (Fintype.card K + 1) := by
    have h := sum_congr (s₁ := univ) rfl (fun y _ => affine_degree x y)
    simpa [sum_add_distrib] using h
  have all := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at all
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [infinity_degree,sum_const,card_univ,smul_eq_mul]
  linarith only [all]

#print axioms infinity_degree
#print axioms affine_degree
#print axioms edges

end Erdos614.Affine
