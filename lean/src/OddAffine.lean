module

public import Mathlib

/-!
# Affine coordinates for the polarity graph with one point removed

The affine point (x,y) sees points (u,xu−y), with the loop omitted,
and also the vertex at infinity indexed by x. No two vertices at
infinity are adjacent. The common-neighbor argument works over any field.
-/

@[expose] public section
namespace Erdos614.Affine
open Sum

abbrev Vertex (K : Type) := (K × K) ⊕ K

/-- Incidence with the polar line, omitting self-incidence. -/
def graph (K : Type) [Field K] : SimpleGraph (Vertex K) where
  Adj
    | inl p, inl r => p ≠ r ∧ p.1 * r.1 = p.2 + r.2
    | inl p, inr a => p.1 = a
    | inr a, inl p => p.1 = a
    | inr _, inr _ => False
  symm := ⟨by
    rintro (p | a) (r | b) h
    · exact ⟨Ne.symm h.1, (mul_comm _ _).trans (h.2.trans (add_comm _ _))⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p | a) h
    · exact h.1 rfl
    · exact h⟩

variable {K : Type} [Field K]

@[simp] theorem adj_ll {p r : K × K} :
    (graph K).Adj (inl p) (inl r) ↔ p ≠ r ∧ p.1 * r.1 = p.2 + r.2 := Iff.rfl

@[simp] theorem adj_lr {p : K × K} {a : K} :
    (graph K).Adj (inl p) (inr a) ↔ p.1 = a := Iff.rfl

@[simp] theorem adj_rl {p : K × K} {a : K} :
    (graph K).Adj (inr a) (inl p) ↔ p.1 = a := Iff.rfl

@[simp] theorem not_adj_rr {a b : K} : ¬ (graph K).Adj (inr a) (inr b) := id

private theorem same_column {p r t : K × K}
    (hp : (graph K).Adj (inl p) (inl t)) (hr : (graph K).Adj (inl r) (inl t))
    (eq : p.1 = r.1) : p = r := by
  have h := (adj_ll.mp hp).2
  rw [eq, (adj_ll.mp hr).2] at h
  exact Prod.ext eq (add_right_cancel h.symm)

private theorem mixed {p : K × K} {a : K} {c d : Vertex K}
    (pc : (graph K).Adj (inl p) c) (ac : (graph K).Adj (inr a) c)
    (pd : (graph K).Adj (inl p) d) (ad : (graph K).Adj (inr a) d) : c = d := by
  rcases c with c | c
  · rcases d with d | d
    · exact congrArg inl (same_column pc.symm pd.symm
        ((adj_rl.mp ac).trans (adj_rl.mp ad).symm))
    · exact (not_adj_rr ad).elim
  · exact (not_adj_rr ac).elim

/-- Distinct vertices have at most one common neighbor. -/
theorem unique {a b c d : Vertex K} (hne : a ≠ b)
    (ac : (graph K).Adj a c) (bc : (graph K).Adj b c)
    (ad : (graph K).Adj a d) (bd : (graph K).Adj b d) : c = d := by
  rcases a with p | a <;> rcases b with r | b
  · rcases c with c | c <;> rcases d with d | d
    · have neq : p.1 ≠ r.1 := fun eq => hne (congrArg inl (same_column ac bc eq))
      have e : (p.1 - r.1) * (c.1 - d.1) = 0 := by
        rw [sub_mul, mul_sub, mul_sub, (adj_ll.mp ac).2, (adj_ll.mp ad).2,
          (adj_ll.mp bc).2, (adj_ll.mp bd).2]
        ring
      exact congrArg inl (same_column ac.symm ad.symm
        (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr neq))))
    · exact (hne (congrArg inl (same_column ac bc
        ((adj_lr.mp ad).trans (adj_lr.mp bd).symm)))).elim
    · exact (hne (congrArg inl (same_column ad bd
        ((adj_lr.mp ac).trans (adj_lr.mp bc).symm)))).elim
    · exact congrArg inr ((adj_lr.mp ac).symm.trans (adj_lr.mp ad))
  · exact mixed ac bc ad bd
  · exact mixed bc ac bd ad
  · rcases c with c | c
    · exact (hne (congrArg inr ((adj_rl.mp ac).symm.trans (adj_rl.mp bc)))).elim
    · exact (not_adj_rr ac).elim

#print axioms unique

end Erdos614.Affine
