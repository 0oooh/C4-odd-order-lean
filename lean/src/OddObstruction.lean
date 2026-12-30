module

public import OddSupports
public import OddProfile
public import OddCorrection

/-!
# Eliminating missing pairs of high vertices at plane order

On the rows R the low incidence and missing-pair blocks satisfy the
hypotheses of the real correction theorem. If two high vertices miss
each other, their neighborhoods are disjoint. One endpoint therefore
has missing weight at most W/2, producing a short column relation.
-/
@[expose] public section
namespace Erdos614.Odd.Plane
open Finset Matrix
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ)

/-- The real incidence block on R by L. -/
def incidenceBlock : Matrix ↥(R G q) ↥(L G q) ℝ :=
  Matrix.of fun r i => if G.Adj r i then 1 else 0

/-- Keep the target block integer valued for the integrality step. -/
def missingBlock : Matrix ↥(R G q) ↥(L G q) ℤ :=
  Matrix.of fun r i => U G r i

private theorem high_zero {i : Fin n} (hi : i ∈ H G q) : delta G q i = 0 := by
  rw [delta, (mem_H G q).mp hi]
  push_cast
  ring

private theorem omitted_zero (cap : ∀ i, G.degree i ≤ q+1)
    (r : ↥(R G q)) {i : Fin n} (hi : i ∉ L G q) : U G r i = 0 :=
  ((mem_R G q).mp r.prop).2 i
    ((mem_H G q).mpr (outside_low G q cap (mem_compl.mpr hi)))

private theorem high_sum (hf : Sparse G 2) (hn : n = q^2+q+1)
    {i : Fin n} (hi : i ∈ H G q) :
    u G i = ∑ v ∈ G.neighborFinset i, delta G q v := by
  rw [plane_row G q hf hn,high_zero G q hi,mul_zero,zero_add]

private theorem sum_on_low (f : Fin n → ℝ) (hz : ∀ i ∉ L G q, f i = 0) :
    (∑ i : ↥(L G q), f i) = ∑ i, f i := by
  refine (sum_attach (L G q) f).trans ?_
  exact sum_subset (subset_univ _) fun i _ hi => hz i hi

/-- Multiplication by the incidence block for a vector supported on L. -/
theorem incidence_full (r : ↥(R G q)) (f : Fin n → ℝ)
    (hz : ∀ i ∉ L G q, f i = 0) :
    (incidenceBlock G q *ᵥ (fun i => f i)) r = ∑ i ∈ G.neighborFinset r, f i := by
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  simp only [mulVec,dotProduct,incidenceBlock,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  exact sum_on_low G q (fun i => if G.Adj r i then f i else 0)
    (fun i hi => by simp [hz i hi])

private theorem missing_full (cap : ∀ i, G.degree i ≤ q+1)
    (r : ↥(R G q)) (f : Fin n → ℝ) :
    ((missingBlock G q).map Int.cast *ᵥ (fun i => f i)) r =
      ∑ i, (U G r i : ℝ) * f i := by
  exact sum_on_low G q (fun i => (U G r i : ℝ) * f i)
    (fun i hi => by simp [omitted_zero G q cap r hi])

/-- The commutator on R by H, expressed as a vector indexed by R. -/
theorem restricted_high (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (r : ↥(R G q)) {j : Fin n} (hj : j ∈ H G q) :
    (∑ i ∈ G.neighborFinset r, (U G j i : ℝ)) =
      ((missingBlock G q).map Int.cast *ᵥ
        (fun i => if G.Adj j i then (1 : ℝ) else 0)) r := by
  have comm := commutator G q hf r j
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    high_zero G q hj, high_zero G q ((mem_R G q).mp r.prop).1,
    sub_self, mul_zero, sub_eq_zero] at comm
  have e : (∑ i ∈ G.neighborFinset r, U G j i) =
      ∑ i ∈ G.neighborFinset j, U G r i := by
    rw [sum_congr rfl (fun i _ => U_symm G j i)]
    exact comm
  rw [missing_full G q cap r (fun i => if G.Adj j i then (1 : ℝ) else 0)]
  have e' : (∑ i ∈ G.neighborFinset r, (U G j i : ℝ)) =
      ∑ i ∈ G.neighborFinset j, (U G r i : ℝ) := by exact_mod_cast e
  rw [e',SimpleGraph.neighborFinset_eq_filter,sum_filter]
  simp only [mul_ite,mul_one,mul_zero]

/-- The restricted blocks commute after transposing the second factor. -/
theorem restricted_comm (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1) :
    incidenceBlock G q * ((missingBlock G q).map Int.cast : Matrix _ _ ℝ)ᵀ =
      (missingBlock G q).map Int.cast * (incidenceBlock G q)ᵀ := by
  ext r j
  change (incidenceBlock G q *ᵥ fun i => (U G j i : ℝ)) r =
    ((missingBlock G q).map Int.cast *ᵥ fun i => if G.Adj j i then (1 : ℝ) else 0) r
  rw [incidence_full G q r (fun i => (U G j i : ℝ))
    (fun i hi => by simp [omitted_zero G q cap j hi])]
  exact restricted_high G q hf cap r ((mem_R G q).mp j.prop).1

/-- All misses of a row in R occur at low vertices. -/
theorem restricted_sums (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) :
    (missingBlock G q).map Int.cast *ᵥ (fun _ => (1 : ℝ)) =
      incidenceBlock G q *ᵥ (fun i => (delta G q i : ℝ)) := by
  funext r
  have hz (i : Fin n) (hi : i ∉ L G q) : (delta G q i : ℝ) = 0 := by
    rw [high_zero G q ((mem_H G q).mpr (outside_low G q cap (mem_compl.mpr hi)))]
    simp
  rw [missing_full G q cap r (fun _ => 1),
    incidence_full G q r (fun i => (delta G q i : ℝ)) hz]
  simp only [mul_one]
  have e := high_sum G q hf hn ((mem_R G q).mp r.prop).1
  unfold u at e
  exact_mod_cast e

#print axioms restricted_comm
#print axioms restricted_sums

private def extendLow (x : ↥(L G q) → ℝ) (i : Fin n) : ℝ :=
  if hi : i ∈ L G q then x ⟨i,hi⟩ else 0

private theorem sum_restrict (r : Fin n) (T : Finset (Fin n)) (x : Fin n → ℝ)
    (support : ∀ i ∉ T, x i = 0) :
    (∑ i ∈ T with G.Adj r i, x i) = ∑ i ∈ G.neighborFinset r, x i := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  refine sum_subset (filter_subset_filter _ (subset_univ _)) ?_
  intro i hi hout
  exact support i (fun h => hout (mem_filter.mpr ⟨h,(mem_filter.mp hi).2⟩))

private theorem sum_extended (r : ↥(R G q)) (T : Finset (Fin n))
    (sub : L G q ⊆ T) (x : ↥(L G q) → ℝ) :
    (∑ i ∈ T with G.Adj r i, extendLow G q x i) = (incidenceBlock G q *ᵥ x) r := by
  have hz (i : Fin n) (hi : i ∉ L G q) : extendLow G q x i = 0 := dite_eq_right hi
  rw [sum_restrict G r T _ (fun i hi => hz i (fun h => hi (sub h))),
    ← incidence_full G q r _ hz]
  simp [extendLow]

/-- Injectivity for the low block follows from the ambient rank test for T = L. -/
theorem restricted_injective
    (rankL : ∀ x : Fin n → ℝ, (∀ r ∈ R G q, ∑ i ∈ L G q with G.Adj r i, x i = 0) →
      ∀ i ∈ L G q, x i = 0) :
    Function.Injective (incidenceBlock G q).mulVec := by
  intro x y e
  have sub : incidenceBlock G q *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  have hz := rankL (extendLow G q (x-y)) (fun r hr =>
    (sum_extended G q ⟨r,hr⟩ (L G q) (Subset.refl _) (x-y)).trans (congrFun sub ⟨r,hr⟩))
  apply sub_eq_zero.mp
  funext i
  simpa only [extendLow,dite_eq_left i.prop,Pi.zero_apply] using hz i i.prop

private theorem low_weight (cap : ∀ i, G.degree i ≤ q+1) :
    ((L G q).card : ℤ) ≤ W G q := by
  calc
    _ = ∑ _i ∈ L G q, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ L G q, delta G q i := sum_le_sum fun _ hi => low_delta G q hi
    _ = _ := sum_low_delta G q cap

private theorem low_outside : L G q ⊆ (R G q)ᶜ := by
  intro i hi
  refine mem_compl.mpr fun h => ?_
  have lo := (mem_lowSet G q).mp hi
  have full := (mem_H G q).mp ((mem_R G q).mp h).1
  omega

/-- A missing pair has disjoint neighborhoods. Its two high endpoints
therefore spend at most W in total, with no overlap error. -/
theorem missing_pair_weight (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) {i j : Fin n}
    (hi : i ∈ H G q) (hj : j ∈ H G q) (miss : U G i j ≠ 0) :
    u G i + u G j ≤ W G q := by
  have ne : i ≠ j := fun h => miss (by rw [h,U_diag])
  have dis : Disjoint (G.neighborFinset i) (G.neighborFinset j) := by
    refine disjoint_left.mpr fun k ik jk => miss ((U_zero_iff ne).mpr ⟨k,?_,?_⟩)
    · exact (G.mem_neighborFinset _ _).mp ik
    · exact (G.mem_neighborFinset _ _).mp jk
  rw [high_sum G q hf hn hi, high_sum G q hf hn hj, ← sum_union dis, ← sum_delta]
  exact sum_le_univ_sum_of_nonneg fun i => delta_nonneg cap i

private theorem small_endpoint (hf : Sparse G 2) (cap : ∀ i, G.degree i ≤ q+1)
    (hw : 6*W G q + 2 ≤ 7*(q:ℤ))
    (rank : ∀ T : Finset (Fin n), T ⊆ (R G q)ᶜ → 4*T.card ≤ 7*q →
      ∀ x : Fin n → ℝ, (∀ r ∈ R G q, ∑ i ∈ T with G.Adj r i, x i = 0) → ∀ i ∈ T, x i = 0)
    {K : Matrix ↥(L G q) ↥(L G q) ℝ}
    (corr : incidenceBlock G q * K = (missingBlock G q).map Int.cast)
    {j : Fin n} (hj : j ∈ H G q) (small : 2*u G j ≤ W G q) :
    ∀ i ∈ H G q, U G j i = 0 := by
  let S := univ.filter fun i => U G j i ≠ 0
  let T := L G q ∪ S
  have sub : T ⊆ (R G q)ᶜ := by
    refine union_subset (low_outside G q) ?_
    intro i hi
    refine mem_compl.mpr fun hr => (mem_filter.mp hi).2 ?_
    rw [U_symm G j i]
    exact ((mem_R G q).mp hr).2 j hj
  have mass : (S.card : ℤ) ≤ u G j := by
    calc
      _ = ∑ _i ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ S, U G j i := by
        refine sum_le_sum fun i hi => ?_
        have := (mem_filter.mp hi).2
        have := U_nonneg G j i
        omega
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => U_nonneg G j i
  have size : 4*T.card ≤ 7*q := by
    have h : T.card ≤ (L G q).card + S.card := card_union_le _ _
    have := low_weight G q cap
    omega
  let v : ↥(L G q) → ℝ := fun i => if G.Adj j i then 1 else 0
  let x (i : Fin n) := (U G j i : ℝ) - extendLow G q (K *ᵥ v) i
  have rel (r : Fin n) (hr : r ∈ R G q) :
      (∑ i ∈ T with G.Adj r i, x i) = 0 := by
    have supp (i : Fin n) (hi : i ∉ T) : (U G j i : ℝ) = 0 := by
      have h : U G j i = 0 := by
        by_contra h
        exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ i,h⟩))
      rw [h,Int.cast_zero]
    unfold x
    rw [sum_sub_distrib, sum_restrict G r T _ supp,
      sum_extended G q ⟨r,hr⟩ T subset_union_left (K *ᵥ v), mulVec_mulVec, corr,
      sub_eq_zero]
    exact restricted_high G q hf cap ⟨r,hr⟩ hj
  intro i hi
  by_contra miss
  have mem : i ∈ T := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,miss⟩)
  have out : i ∉ L G q := by
    rw [L,mem_lowSet,(mem_H G q).mp hi]
    omega
  have h := rank T sub size x rel i mem
  simp only [x,extendLow,dite_eq_right out,sub_zero] at h
  exact miss (by exact_mod_cast h)

/-- Section 4.2. Rank for the indicated sets of columns excludes
all missing pairs between two full-degree vertices at plane order. -/
theorem no_X_of_rank (hf : Sparse G 2) (hn : n = q^2+q+1)
    (cap : ∀ i, G.degree i ≤ q+1) (hw : 6*W G q + 2 ≤ 7*(q:ℤ))
    (rank : ∀ T : Finset (Fin n), T ⊆ (R G q)ᶜ → 4*T.card ≤ 7*q →
      ∀ x : Fin n → ℝ, (∀ r ∈ R G q, ∑ i ∈ T with G.Adj r i, x i = 0) → ∀ i ∈ T, x i = 0) :
    X G q = ∅ := by
  have low := low_weight G q cap
  have inj := restricted_injective G q (rank _ (low_outside G q) (by omega))
  obtain ⟨K,⟨corr,_,_⟩,_⟩ := correction (incidenceBlock G q)
    ((missingBlock G q).map Int.cast) inj (restricted_comm G q hf cap)
    (fun i => (delta G q i : ℝ)) (restricted_sums G q hf hn cap)
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨full,out⟩ := mem_sdiff.mp hi
  refine out ((mem_R G q).mpr ⟨full,?_⟩)
  intro j hj
  by_contra miss
  have weight := missing_pair_weight G q hf hn cap full hj miss
  by_cases sm : 2*u G i ≤ W G q
  · exact miss (small_endpoint G q hf cap hw rank corr full sm j hj)
  rw [U_symm G i j] at miss
  exact miss (small_endpoint G q hf cap hw rank corr hj (by omega) i full)

#print axioms restricted_injective
#print axioms missing_pair_weight
#print axioms no_X_of_rank

end
end Erdos614.Odd.Plane
