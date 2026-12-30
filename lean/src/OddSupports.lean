module

public import OddCap

/-!
# Support of complete rows at plane order

These coverage bounds have no edge-count or parity hypotheses.
-/

@[expose] public section
namespace Erdos614.Odd.Plane
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

abbrev C := completeRows G q
abbrev L := lowSet G q
def H := univ.filter fun i => G.degree i = q + 1
def R := (H G q).filter fun i => ∀ j ∈ H G q, U G i j = 0
def X := H G q \ R G q
def NC := (C G q).biUnion (fun i => G.neighborFinset i)

@[simp] theorem mem_H {i : Fin n} : i ∈ H G q ↔ G.degree i = q+1 := by simp [H]

theorem mem_R {i : Fin n} :
    i ∈ R G q ↔ i ∈ H G q ∧ ∀ j ∈ H G q, U G i j = 0 := mem_filter

theorem plane_row (hf : Sparse G 2) (hn : n = q^2+q+1) (i : Fin n) :
    u G i = q * delta G q i + ∑ j ∈ G.neighborFinset i, delta G q j := by
  have en : (n:ℤ) = (q:ℤ)^2+q+1 := by exact_mod_cast hn
  rw [row_general G q hf,en]
  ring

theorem plane_W (hn : n = q^2+q+1) {b : ℕ}
    (he : 2*G.edgeFinset.card + 2*b = q*(q+1)^2) :
    W G q = (q:ℤ)+1+2*b := by
  have en : (n:ℤ) = (q:ℤ)^2+q+1 := by exact_mod_cast hn
  have ez : 2*(G.edgeFinset.card:ℤ) + 2*b = (q:ℤ)*(q+1)^2 := by exact_mod_cast he
  rw [W,en]
  linarith only [ez]

theorem neighbor_high (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {c v : Fin n} (hc : c ∈ C G q) (hv : G.Adj c v) :
    v ∈ H G q := by
  obtain ⟨hd,hu⟩ := mem_completeRows_iff.mp hc
  have he := plane_row G q hf hn c
  have hz : delta G q c = 0 := by unfold delta; omega
  rw [hu,hz,mul_zero,zero_add] at he
  have hl := single_le_sum (f := delta G q) (fun i _ => delta_nonneg cap i)
    ((G.mem_neighborFinset c v).mpr hv)
  have hv0 := delta_nonneg cap v
  rw [mem_H]
  unfold delta at hl hv0 he
  omega

theorem no_low (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {c : Fin n} (hc : c ∈ C G q) :
    Disjoint (G.neighborFinset c) (L G q) := by
  refine disjoint_left.mpr fun v hv hl => ?_
  have h := neighbor_high G q hf hn cap hc ((G.mem_neighborFinset c v).mp hv)
  rw [mem_H] at h
  have := (mem_filter.mp hl).2
  omega

theorem neighbor_R (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {c v : Fin n} (hc : c ∈ C G q) (hv : G.Adj c v) :
    v ∈ R G q := by
  refine (mem_R G q).mpr ⟨neighbor_high G q hf hn cap hc hv,?_⟩
  intro j hj
  obtain ⟨hd,hu⟩ := mem_completeRows_iff.mp hc
  rw [mem_H] at hj
  exact zero_row_neighbor G q hf hu (by unfold delta; rw [hj,hd]) hv

theorem NC_subset_R (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) : NC G q ⊆ R G q := by
  intro v hv
  obtain ⟨c,hc,hv⟩ := mem_biUnion.mp hv
  exact neighbor_R G q hf hn cap hc ((G.mem_neighborFinset c v).mp hv)

/-- The division-free version of (3). -/
theorem uniform_support (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (v : Fin n) :
    (C G q).card ≤ 1 + (q+1)*(G.neighborFinset v ∩ R G q).card := by
  let T := G.neighborFinset v ∩ R G q
  have sub : C G q ⊆ insert v (T.biUnion (fun i => G.neighborFinset i)) := by
    intro c hc
    rcases eq_or_ne c v with rfl|hne
    · exact mem_insert_self _ _
    obtain ⟨w,hcw,hvw⟩ := (mem_filter.mp hc).2.2 v hne
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨w, mem_inter.mpr
      ⟨(G.mem_neighborFinset v w).mpr hvw,neighbor_R G q hf hn cap hc hcw⟩,
        (G.mem_neighborFinset w c).mpr hcw.symm⟩)
  have h := card_biUnion_le_card_mul T (fun i => G.neighborFinset i) (q+1)
    (fun i _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact cap i)
  have he := (card_le_card sub).trans (card_insert_le _ _)
  change (C G q).card ≤ 1 + (q+1)*T.card
  rw [mul_comm]
  omega

theorem uniform_support_of_many (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {m : ℕ} (hq : m ≤ q)
    (hm : (m+1)*q ≤ (C G q).card) (v : Fin n) :
    m ≤ (G.neighborFinset v ∩ R G q).card := by
  have h := uniform_support G q hf hn cap v
  by_contra! hl
  linarith only [hm,h,hq,show 0 < q by omega,Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt hl)]

/-- A neighborhood lower bound for any set of full-degree vertices.
Cauchy is applied on the support, while squared multiplicities count
ordered common-neighbor triples. -/
theorem full_neighborhood (hf : Sparse G 2) (S : Finset (Fin n))
    (hd : ∀ c ∈ S, G.degree c = q+1) :
    (q+1)^2 * S.card ≤ (S.biUnion (fun i => G.neighborFinset i)).card * (q+S.card) := by
  let T := S.biUnion fun i => G.neighborFinset i
  let a (i v : Fin n) : ℕ := if G.Adj i v then 1 else 0
  let t (v : Fin n) := ∑ i ∈ S, a i v
  have hr (i : Fin n) (hi : i ∈ S) : (∑ v, a i v) = q+1 := by
    simp [a, ← SimpleGraph.neighborFinset_eq_filter,hd i hi]
  have he : (∑ v ∈ T, t v) = S.card * (q+1) := by
    have hin : (∑ v ∈ T, t v) = ∑ v, t v := by
      apply sum_subset (subset_univ _)
      intro v _ hv
      refine sum_eq_zero fun i hi => ?_
      exact ite_eq_right (fun h => hv (mem_biUnion.mpr
        ⟨i,hi,(G.mem_neighborFinset i v).mpr h⟩))
    rw [hin, show (∑ v, t v) = ∑ i ∈ S, ∑ v, a i v by unfold t; rw [sum_comm],
      sum_congr rfl hr,sum_const,smul_eq_mul]
  have hprod (i : Fin n) (hi : i ∈ S) (j : Fin n) :
      (∑ v, a i v * a j v) ≤ 1 + if i = j then q else 0 := by
    by_cases h : i = j
    · subst j
      have ha (v : Fin n) : a i v * a i v = a i v := by
        by_cases hj : G.Adj i v <;> simp [a,hj]
      simp [ha,hr i hi,add_comm]
    rw [ite_eq_right h,add_zero]
    have e : (∑ v, a i v * a j v) = Fintype.card (G.commonNeighbors i j) := by
      rw [← Set.toFinset_card, show (G.commonNeighbors i j).toFinset =
          univ.filter (fun v => G.Adj i v ∧ G.Adj j v) by
        ext; simp [SimpleGraph.mem_commonNeighbors]]
      rw [card_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj i v <;> simp [a,h]
    rw [e]
    exact codegree_bound G (by decide) hf h
  have hsq : (∑ v, t v ^ 2) ≤ S.card * (q + S.card) := by
    simp only [t,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (1 + if i = j then q else 0) := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_comm]
        refine sum_le_sum fun j hj => ?_
        simpa only [eq_comm] using hprod j hj i
      _ = _ := by
        rw [← smul_eq_mul,← sum_const]
        refine sum_congr rfl fun i hi => ?_
        simp [sum_add_distrib,hi,add_comm]
  rcases S.card.eq_zero_or_pos with h|h
  · simp [h]
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := t)
  rw [he,Nat.cast_id] at cs
  have t2 : (∑ v ∈ T, t v^2) ≤ S.card*(q+S.card) :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hsq
  apply le_of_mul_le_mul_left _ h
  change S.card * ((q+1)^2*S.card) ≤ S.card * (T.card * (q+S.card))
  linarith only [cs.trans (Nat.mul_le_mul_left T.card t2)]

theorem support_size (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) :
    (q+1)^2 * (C G q).card ≤ (R G q).card * (q+(C G q).card) := by
  have h := full_neighborhood G q hf (C G q) (fun _ hc => (mem_completeRows_iff.mp hc).1)
  exact h.trans (Nat.mul_le_mul_right _ (card_le_card (NC_subset_R G q hf hn cap)))

/-- An explicit bound on the complement of R, which includes X and L. -/
theorem support_complement (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) :
    (R G q)ᶜ.card * (q + (C G q).card) + q*(C G q).card ≤ n*q := by
  have he : (R G q).card + (R G q)ᶜ.card = n := by simp
  have h := support_size G q hf hn cap
  linarith only [h,congrArg (fun m => m * (q+(C G q).card)) he,
    congrArg (fun m => m * (C G q).card) hn]

theorem X_of_many (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hq : 0 < q)
    {m : ℕ} (hc : m*q ≤ (C G q).card) :
    (m+1)*(X G q).card ≤ n := by
  have sub : X G q ⊆ (R G q)ᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have h := support_complement G q hf hn cap
  apply le_of_mul_le_mul_right _ hq
  have le := Nat.mul_le_mul (card_le_card sub) (Nat.add_le_add_left hc q)
  linarith only [le,h,show 0 ≤ q*(C G q).card by omega]

theorem X_of_dense (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {m : ℕ} (hc : n ≤ m*(C G q).card) :
    (X G q).card ≤ m*q := by
  have sub : X G q ⊆ (R G q)ᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have h := support_complement G q hf hn cap
  have hp : 0 < (C G q).card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hc
    omega
  apply le_of_mul_le_mul_right _ hp
  have le := Nat.mul_le_mul (card_le_card sub) (Nat.le_add_left (C G q).card q)
  linarith only [le,h,Nat.mul_le_mul_right q hc,show 0 ≤ q*(C G q).card by omega]

/-- At plane order, every high row outside C has a positive deficit in
its two-step paths. Summing the neighbor weights also controls the full
degree variance. -/
theorem high_budget (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) :
    ((H G q).card : ℤ) - (C G q).card ≤ ∑ i ∈ H G q, u G i ∧
    (∑ i ∈ H G q, u G i) ≤ ((q:ℤ)+1)*W G q - ∑ i, delta G q i ^ 2 := by
  constructor
  · have hsub : C G q ⊆ H G q := fun _ h => (mem_H G q).mpr (mem_completeRows_iff.mp h).1
    have cc : (∑ i ∈ H G q, if i ∈ C G q then (1:ℤ) else 0) = (C G q).card := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
      simp
    rw [← cc, show ((H G q).card:ℤ) = ∑ _i ∈ H G q, (1:ℤ) by simp, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have hu := u_nonneg G i
    split
    · omega
    · rename_i he
      have hu' : u G i ≠ 0 := fun hz =>
        he (mem_completeRows_iff.mpr ⟨(mem_H G q).mp hi,hz⟩)
      omega
  · have eq (i : Fin n) (hi : i ∈ H G q) :
        u G i = ∑ j ∈ G.neighborFinset i, delta G q j := by
      have hz : delta G q i = 0 := by
        have := (mem_H G q).mp hi
        unfold delta
        omega
      rw [plane_row G q hf hn,hz,mul_zero,zero_add]
    rw [sum_congr rfl eq]
    refine (sum_le_univ_sum_of_nonneg (fun i => sum_nonneg fun j _ => delta_nonneg cap j)).trans ?_
    rw [sum_neighbors,← sum_delta G q,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => le_of_eq (by unfold delta; ring)

#print axioms high_budget
#print axioms X_of_many
#print axioms X_of_dense
#print axioms plane_row
#print axioms plane_W
#print axioms no_low
#print axioms NC_subset_R
#print axioms uniform_support
#print axioms uniform_support_of_many
#print axioms full_neighborhood
#print axioms support_size
#print axioms support_complement
end
end Erdos614.Odd.Plane
