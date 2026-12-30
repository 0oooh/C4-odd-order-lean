module

public import OddSingleMiss

/-!
# Small exceptional sets in the far branch

The excess above one low neighbor has a bounded second moment by codegree.
The contribution from low vertices of deficiency greater than one is
bounded separately by counting their incident edges.
-/
@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- Count ordered pairs of distinct neighbors in S over all middle vertices. -/
theorem hits_product (free : Sparse G 2) (S : Finset (Fin n)) :
    (∑ i, hits G S i * (hits G S i - 1)) ≤ S.card^2 := by
  have per (x : Fin n) (hx : x ∈ S) :
      (∑ i ∈ G.neighborFinset x, (hits G S i - 1)) ≤ S.card := by
    have e (i : Fin n) (hi : i ∈ G.neighborFinset x) :
        hits G S i - 1 = ∑ y ∈ S.erase x, if G.Adj i y then 1 else 0 := by
      have hm : x ∈ S.filter (G.Adj i) := mem_filter.mpr
        ⟨hx, ((G.mem_neighborFinset x i).mp hi).symm⟩
      have eq : (S.erase x).filter (G.Adj i) = (S.filter (G.Adj i)).erase x := by
        ext j
        simp [and_assoc]
      rw [← card_filter,eq,card_erase_of_mem hm]
      rfl
    rw [sum_congr rfl e,sum_comm]
    have each (y : Fin n) (hy : y ∈ S.erase x) :
        (∑ i ∈ G.neighborFinset x, if G.Adj i y then 1 else 0) ≤ 1 := by
      have eq : (G.neighborFinset x).filter (fun i => G.Adj i y) =
          (G.commonNeighbors x y).toFinset := by
        ext i
        simp only [mem_filter,SimpleGraph.mem_neighborFinset,Set.mem_toFinset,
          SimpleGraph.mem_commonNeighbors,G.adj_comm i y]
      rw [← card_filter,eq,Set.toFinset_card]
      exact codegree_bound G (by decide) free (mem_erase.mp hy).1.symm
    exact (sum_le_sum each).trans (by simpa using card_le_card (erase_subset x S))
  have eq (i : Fin n) : hits G S i * (hits G S i - 1) =
      ∑ x ∈ S, if G.Adj x i then (hits G S i - 1) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    simp only [hits,G.adj_comm i]
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter]
  exact (sum_le_sum per).trans (by simp [sq])

/-- Truncation removes the diagonal term in the second moment. -/
theorem hits_cauchy (free : Sparse G 2) (S E : Finset (Fin n))
    {r : ℕ} (size : E.card ≤ r^2) :
    (∑ i ∈ E, (hits G S i - 1)) ≤ S.card * r := by
  have sqs : (∑ i ∈ E, (hits G S i - 1)^2) ≤ S.card^2 := by
    refine le_trans ?_ (hits_product G free S)
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := E) fun _ => Nat.zero_le _)
    exact sum_le_sum fun i _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have cs := sq_sum_le_card_mul_sum_sq (s := E) (f := fun i => hits G S i - 1)
  rw [Nat.cast_id] at cs
  have bound := cs.trans (Nat.mul_le_mul size sqs)
  by_contra! h
  have big := Nat.mul_self_lt_mul_self h
  linarith only [bound,big]

private theorem low_card (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ)) :
    (lowSet G q).card ≤ 2*q := by
  have h := sum_le_sum (s := lowSet G q) fun i hi => low_delta G q hi
  rw [sum_low_delta G q cap] at h
  have hh : ((lowSet G q).card : ℤ) ≤ 2*(q:ℤ) := by simpa using h.trans hw
  exact_mod_cast hh

/-- Every unit of deficiency above one is seen at most q times. -/
theorem far_excess (cap : ∀ i, G.degree i ≤ q+1) (hw : W G q ≤ 2*(q:ℤ))
    (E : Finset (Fin n)) :
    (∑ i ∈ E, (sigma G q i - hits G (lowSet G q) i)) ≤
      q*(2*(q:ℤ)-(lowSet G q).card) := by
  have eq (i : Fin n) : sigma G q i - hits G (lowSet G q) i =
      ∑ j ∈ lowSet G q, if G.Adj i j then delta G q j - 1 else 0 := by
    have he : sigma G q i = ∑ j ∈ (lowSet G q).filter (G.Adj i), delta G q j := by
      symm
      apply sum_subset
      · intro j hj
        exact (G.mem_neighborFinset i j).mpr (mem_filter.mp hj).2
      · intro j hj hn
        have hout : j ∈ (lowSet G q)ᶜ := mem_compl.mpr fun h =>
          hn (mem_filter.mpr ⟨h,(G.mem_neighborFinset i j).mp hj⟩)
        have := outside_low G q cap hout
        unfold delta
        omega
    rw [he,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hits]
  simp_rw [eq]
  rw [sum_comm]
  have each (j : Fin n) (hj : j ∈ lowSet G q) :
      (∑ i ∈ E, if G.Adj i j then delta G q j - 1 else 0) ≤
        q*(delta G q j - 1) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hd : (E.filter fun i => G.Adj i j).card ≤ q := by
      refine le_trans (card_le_card (t := G.neighborFinset j) ?_) ?_
      · intro i hi
        exact (G.mem_neighborFinset j i).mpr (mem_filter.mp hi).2.symm
      · rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (mem_lowSet G q).mp hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      (sub_nonneg.mpr (low_delta G q hj))
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum,sum_sub_distrib,sum_low_delta G q cap,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg q)

/-- Bound missing mass on exceptional full-degree rows. -/
theorem far_mass (free : Sparse G 2) (hn : n = q^2+q) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) (E : Finset (Fin n)) (high : E ⊆ (lowSet G q)ᶜ)
    {r : ℕ} (size : E.card ≤ r^2) :
    (∑ i ∈ E, u G i) ≤ 2*(q:ℤ)*r + q*(2*(q:ℤ)-(lowSet G q).card) := by
  have each (i : Fin n) (hi : i ∈ E) :
      u G i ≤ ((hits G (lowSet G q) i - 1 : ℕ) : ℤ) +
        (sigma G q i - hits G (lowSet G q) i) := by
    have hz : delta G q i = 0 := by
      have := outside_low G q cap (high hi)
      unfold delta
      omega
    rw [row G q free (by simpa [pow_two] using hn),hz,mul_zero]
    unfold sigma
    omega
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (far_excess G q cap hw E)
  rw [← Nat.cast_sum]
  exact_mod_cast (hits_cauchy G free _ E size).trans (Nat.mul_le_mul_right r (low_card G q cap hw))

/-- The internal low incidences count each edge inside the low set twice. -/
theorem far_internal (free : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : W G q ≤ 2*(q:ℤ)) {r : ℕ} (size : (lowSet G q).card ≤ r^2) :
    (∑ i ∈ lowSet G q, (hits G (lowSet G q) i : ℤ)) ≤ 2*(q:ℤ)+2*(q:ℤ)*r := by
  have hl := low_card G q cap hw
  have hc := (hits_cauchy G free (lowSet G q) _ size).trans (Nat.mul_le_mul_right r hl)
  have each (i : Fin n) (_hi : i ∈ lowSet G q) :
      hits G (lowSet G q) i ≤ 1 + (hits G (lowSet G q) i - 1) := by omega
  have h := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  rw [← Nat.cast_sum]
  exact_mod_cast h.trans (Nat.add_le_add hl hc)

#print axioms hits_product
#print axioms hits_cauchy
#print axioms far_excess
#print axioms far_mass
#print axioms far_internal

end
end Erdos614.Odd.Cover
