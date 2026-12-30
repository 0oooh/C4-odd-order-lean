module

public import Mathlib

/-!
# Private rows and deletion of exceptional columns

The support H i consists of the high rows incident to column i.
Every other column can account for at most one of these rows.
-/

public section
namespace Erdos614.Odd
open Finset

variable {ι ρ : Type*} [DecidableEq ρ] {H : ι → Finset ρ}
  {B : Finset ι} {i : ι}

/-- Discarding all rows meeting the exceptional columns B costs at
most |B| rows from a column outside B. -/
theorem rows_lost (hover : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1) (hi : i ∉ B) :
    (H i ∩ B.biUnion H).card ≤ B.card := by
  rw [inter_comm, biUnion_inter]
  refine card_biUnion_le.trans ?_
  have bound (j : ι) (hj : j ∈ B) : (H j ∩ H i).card ≤ 1 :=
    hover j i (fun he => hi (he ▸ hj))
  simpa using sum_le_sum bound

/-- A lower bound on the number of rows left after the deletion. -/
theorem rows_retained (hover : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1) (hi : i ∉ B) :
    (H i).card ≤ (H i \ B.biUnion H).card + B.card := by
  have h := rows_lost hover hi
  have e := card_sdiff_add_card_inter (H i) (B.biUnion H)
  omega

/-- An exceptional column with at least |B| rows has a row incident
to no other exceptional column. -/
theorem private_row (hover : ∀ i j, i ≠ j → (H i ∩ H j).card ≤ 1) (hi : i ∈ B)
    (hsize : B.card ≤ (H i).card) : ∃ r ∈ H i, ∀ j ∈ B, j ≠ i → r ∉ H j := by
  classical
  have h := rows_retained hover (notMem_erase i B)
  rw [card_erase_of_mem hi] at h
  have hb := card_pos.mpr ⟨i,hi⟩
  have hp : 0 < (H i \ (B.erase i).biUnion H).card := by omega
  obtain ⟨r,hr⟩ := card_pos.mp hp
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
  exact ⟨r,hr,fun j hj hne hmem => hn (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,hmem⟩)⟩

#print axioms rows_lost
#print axioms rows_retained
#print axioms private_row

end Erdos614.Odd
