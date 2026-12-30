module
public import OddSmallRowsCount

/-!
# Low columns with many single witnesses
-/
@[expose] public section
namespace Erdos614.Odd.Small
open Finset Cover
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

noncomputable def core (m : ℕ) := (lowSet G q).filter fun y => m ≤ (singles G q y).card

theorem mem_core {m : ℕ} {y : Fin n} :
    y ∈ core G q m ↔ y ∈ lowSet G q ∧ m ≤ (singles G q y).card := mem_filter

#print axioms mem_core
end Erdos614.Odd.Small
