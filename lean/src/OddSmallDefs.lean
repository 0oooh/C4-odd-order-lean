module
public import OddLargeRows

/-!
# High vertices with one missing partner at order q²+q
-/

@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

noncomputable def X : Finset (Fin n) := (lowSet G q)ᶜ.filter fun i => u G i = 1
noncomputable def Xy (y : Fin n) : Finset (Fin n) := (X G q).filter (G.Adj y)
noncomputable def r (y : Fin n) : ℤ := (q : ℤ) - (Xy G q y).card

theorem mem_X {i : Fin n} :
    i ∈ X G q ↔ i ∉ lowSet G q ∧ u G i = 1 := by
  simp [X]

#print axioms mem_X
end Erdos614.Odd.Small
