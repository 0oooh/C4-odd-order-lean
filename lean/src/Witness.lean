module

public import TraceTwo
public import GlobalBound

/-!
# Disjoint neighborhoods certified by full-degree witnesses

For a C₄-free graph, count length-three walks in both directions.
Replace the diagonal of the codegree matrix by ones. The change cancels
between two vertices of equal degree and between any two nonneighbors.
-/

@[expose] public section
namespace Erdos614.Witness
open Finset
open scoped Classical
noncomputable section
variable {n q : ℕ} {G : SimpleGraph (Fin n)}

def paths (G : SimpleGraph (Fin n)) (x y : Fin n) :=
  Fintype.card (G.commonNeighbors x y)

def slot (G : SimpleGraph (Fin n)) (x y : Fin n) :=
  if x = y then 1 else paths G x y

theorem bound (h : Sparse G 2) (x y : Fin n) : slot G x y ≤ 1 := by
  unfold slot
  split
  · exact le_rfl
  · exact codegree_bound G (by decide) h (by assumption)

private theorem walks (G : SimpleGraph (Fin n)) (a b : Fin n) :
    ∑ v ∈ G.neighborFinset a, paths G b v =
    ∑ v ∈ G.neighborFinset b, paths G a v := by
  have eq (x y : Fin n) : paths G x y =
      ∑ v ∈ G.neighborFinset x, if G.Adj v y then 1 else 0 := by
    rw [paths,← Set.toFinset_card,← card_filter]
    congr 1
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, mem_filter,
      SimpleGraph.mem_neighborFinset, G.adj_comm v y]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm x y]

private theorem same (G : SimpleGraph (Fin n)) (a : Fin n) :
    paths G a a = G.degree a := by
  rw [paths,← Set.toFinset_card,← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp [SimpleGraph.mem_commonNeighbors]

private theorem replace_diag (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (∑ v ∈ G.neighborFinset a, slot G b v) + (if G.Adj a b then G.degree b else 0) =
    (∑ v ∈ G.neighborFinset a, paths G b v) + (if G.Adj a b then 1 else 0) := by
  have h : (∑ v ∈ G.neighborFinset a, (slot G b v + if b=v then G.degree b else 0)) =
      ∑ v ∈ G.neighborFinset a, (paths G b v + if b=v then 1 else 0) := by
    refine sum_congr rfl fun v _ => ?_
    by_cases e : b = v
    · subst v; simp [slot,same,add_comm]
    · simp [slot,e]
  simpa [sum_add_distrib] using h

theorem reverse (G : SimpleGraph (Fin n)) {a b : Fin n}
    (h : G.Adj a b → G.degree a = G.degree b) :
    ∑ v ∈ G.neighborFinset a, slot G b v =
    ∑ v ∈ G.neighborFinset b, slot G a v := by
  have p := replace_diag G a b
  have r := replace_diag G b a
  rw [walks G a b] at p
  rw [G.adj_comm b a] at r
  by_cases e : G.Adj a b
  · rw [h e] at r
    omega
  · simp only [ite_eq_right e,add_zero] at p r
    exact p.trans r.symm

def miss (G : SimpleGraph (Fin n)) (a b : Fin n) := 1 - slot G a b

/-- A full-degree vertex with one specified neighbor and all other neighbors full. -/
structure Single (G : SimpleGraph (Fin n)) (q : ℕ) (a x : Fin n) : Prop where
  full : G.degree a = q+1
  linked : G.Adj a x
  rest : ∀ v ∈ (G.neighborFinset a).erase x, G.degree v = q+1

theorem accounting (h : Sparse G 2) {b y : Fin n} (hy : Single G q b y) :
    (∑ z, miss G b z) + G.degree y + q*q = n := by
  have hsum : (∑ z, miss G b z) + (∑ z, slot G b z) = n := by
    rw [← sum_add_distrib]
    convert sum_const_nat (s:=univ) (m:=1)
      (f:=fun z => miss G b z + slot G b z) (fun z _ => Nat.sub_add_cancel (bound h b z)) using 1
    simp
  have hslot : (∑ z, slot G b z) = (∑ z ∈ univ.erase b, paths G b z)+1 := by
    rw [← add_sum_erase _ (slot G b) (mem_univ b),add_comm]
    congr 1
    · exact sum_congr rfl fun z hz => ite_eq_right (Ne.symm (mem_erase.mp hz).1)
    · simp [slot]
  have hm := (G.mem_neighborFinset b y).mpr hy.linked
  have hn : ((G.neighborFinset b).erase y).card = q := by
    rw [card_erase_of_mem hm,SimpleGraph.card_neighborFinset_eq_degree,hy.full]; omega
  have e : (∑ z ∈ (G.neighborFinset b).erase y, (G.degree z-1)) = q*q := by
    rw [sum_const_nat (m:=q) (fun z hz => by rw [hy.rest z hz];omega),hn]
  unfold paths at hslot
  rw [codegree_row,← add_sum_erase _ (fun z => G.degree z-1) hm,e] at hslot
  have ypos := G.degree_pos_iff_exists_adj y |>.mpr ⟨b,hy.linked.symm⟩
  omega

private theorem local_cost (h : Sparse G 2) {b y : Fin n} (hy : Single G q b y)
    (v : Fin n) (hv : G.degree v = q+1) :
    1 ≤ slot G v y + ∑ z ∈ G.neighborFinset v, miss G b z := by
  have hsum : (∑ z ∈ G.neighborFinset v, miss G b z) +
      (∑ z ∈ G.neighborFinset v, slot G b z) = q+1 := by
    unfold miss
    rw [← sum_add_distrib,sum_const_nat (m:=1) (fun z _ => Nat.sub_add_cancel (bound h b z)),
        SimpleGraph.card_neighborFinset_eq_degree,hv,mul_one]
  have hm := (G.mem_neighborFinset b y).mpr hy.linked
  rw [reverse G (fun _ => hv.trans hy.full.symm),← add_sum_erase _ (slot G v) hm] at hsum
  have u : (∑ z ∈ (G.neighborFinset b).erase y, slot G v z) ≤ q := by
    refine le_trans (sum_le_sum fun z _ => bound h v z) ?_
    rw [sum_const,smul_eq_mul,card_erase_of_mem hm,SimpleGraph.card_neighborFinset_eq_degree,hy.full]
    omega
  omega

private theorem cross (h : Sparse G 2) {a b : Fin n} (hab : slot G b a = 1) :
    (∑ v ∈ G.neighborFinset a, ∑ z ∈ G.neighborFinset v, miss G b z) ≤
      ∑ z, miss G b z := by
  have eq (v : Fin n) : (∑ z ∈ G.neighborFinset v, miss G b z) =
      ∑ z, if G.Adj v z then miss G b z else 0 := by
    rw [SimpleGraph.neighborFinset_eq_filter,sum_filter]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  by_cases e : z = a
  · subst z; simp [miss,hab]
  have eq' : ((G.neighborFinset a).filter fun v => G.Adj v z) =
      (G.commonNeighbors a z).toFinset := by
    ext v
    simp only [Set.mem_toFinset,SimpleGraph.mem_commonNeighbors,mem_filter,
      SimpleGraph.mem_neighborFinset,G.adj_comm z]
  rw [← sum_filter,eq',sum_const,smul_eq_mul,Set.toFinset_card]
  exact (Nat.mul_le_mul_right _ (codegree_bound G (by decide) h (Ne.symm e))).trans (by simp)

/-- A matched pair of single witnesses detects two disjoint open neighborhoods.
The result also applies below the order q²+q. -/
theorem disjoint (h : Sparse G 2) (hn : n ≤ q*q+q)
    {a b x y : Fin n} (hx : Single G q a x) (hy : Single G q b y)
    (hay : ¬G.Adj a y) (hab : slot G b a = 1) :
    Disjoint (G.neighborSet x) (G.neighborSet y) := by
  let T := (G.neighborFinset a).erase x
  have hm := (G.mem_neighborFinset a x).mpr hx.linked
  have ht : T.card = q := by
    unfold T
    rw [card_erase_of_mem hm,SimpleGraph.card_neighborFinset_eq_degree,hx.full]
    omega
  have hs : (∑ _v ∈ T, 1) ≤
      ∑ v ∈ T, (slot G v y + ∑ z ∈ G.neighborFinset v, miss G b z) :=
    sum_le_sum fun v hv => local_cost h hy v (hx.rest v hv)
  rw [sum_const,smul_eq_mul,mul_one,ht,sum_add_distrib] at hs
  have hs' := (sum_le_sum_of_subset (f:=fun v => ∑ z ∈ G.neighborFinset v, miss G b z)
    (erase_subset x (G.neighborFinset a))).trans (cross h hab)
  have he : (∑ v ∈ G.neighborFinset a, slot G y v) ≤ G.degree y := by
    rw [reverse G (fun he => (hay he).elim)]
    refine (sum_le_sum fun v _ => bound h a v).trans ?_
    simp
  rw [← add_sum_erase _ (slot G y) hm] at he
  have sym (v : Fin n) : slot G v y = slot G y v := by
    unfold slot paths
    by_cases hv : v = y
    · subst v; rfl
    · simp only [ite_eq_right hv,ite_eq_right (Ne.symm hv)]
      rw [← Set.toFinset_card, ← Set.toFinset_card]
      congr 1
      ext z
      simp [SimpleGraph.mem_commonNeighbors,and_comm]
  simp_rw [sym] at hs
  have e := accounting h hy
  have zero : slot G y x = 0 := by unfold T at hs;omega
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  have hp : 0 < paths G y x :=
    Fintype.card_pos_iff.mpr ⟨⟨z,G.mem_commonNeighbors.mpr ⟨hzy,hzx⟩⟩⟩
  unfold slot at zero
  split at zero <;> omega

/-- Select a new neighborhood using the full-degree witnesses. Each pair is
allowed to use a different pair of witnesses. -/
theorem trace (h : Sparse G 2) (hn : n ≤ q*q+q) {S : Finset (Fin n)}
    (hw : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ a b, Single G q a x ∧ Single G q b y ∧ ¬ G.Adj a y ∧ slot G b a = 1) :
    TraceOK G 2 S := by
  refine (trace_two_disjoint_iff G S).mpr ?_
  intro x hxs y hys hne
  obtain ⟨a,b,hx,hy,hay,hab⟩ := hw x hxs y hys hne
  exact disjoint h hn hx hy hay hab

#print axioms bound
#print axioms reverse
#print axioms accounting
#print axioms disjoint
#print axioms trace

/-- The missing-pair rectangle bound. The chosen part of N(a) consists
of vertices of the same degree as b. -/
theorem rectangle (h : Sparse G 2) {a b : Fin n} (hab : slot G b a = 1)
    {T : Finset (Fin n)} (ht : T ⊆ G.neighborFinset a)
    (hd : ∀ v ∈ T, G.degree v = G.degree b) :
    (∑ v ∈ T, ∑ z ∈ G.neighborFinset b, miss G v z) ≤ ∑ z, miss G b z := by
  have row (i j : Fin n) : (∑ z ∈ G.neighborFinset i, miss G j z) +
      (∑ z ∈ G.neighborFinset i, slot G j z) = G.degree i := by
    unfold miss
    rw [← sum_add_distrib,sum_const_nat (m:=1) (fun z _ => Nat.sub_add_cancel (bound h j z)),
        SimpleGraph.card_neighborFinset_eq_degree,mul_one]
  refine le_trans ?_ ((sum_le_sum_of_subset (f:=fun v => ∑ z ∈ G.neighborFinset v, miss G b z)
    ht).trans (cross h hab))
  refine sum_le_sum fun v hv => ?_
  have p := row b v
  have e := row v b
  rw [reverse G (fun _ => hd v hv),hd v hv] at e
  omega

/-- When one column exhausts the budget, every other entry is zero. -/
theorem saturated (h : Sparse G 2) {a b : Fin n} (hab : slot G b a = 1)
    {T : Finset (Fin n)} (ht : T ⊆ G.neighborFinset a)
    (hd : ∀ v ∈ T, G.degree v = G.degree b)
    {z : Fin n} (hz : G.Adj b z) (he : (∑ w, miss G b w) ≤ ∑ v ∈ T, miss G v z)
    {v w : Fin n} (hv : v ∈ T) (hw : G.Adj b w) (hne : w ≠ z) :
    miss G v w = 0 := by
  have hm := (G.mem_neighborFinset b z).mpr hz
  have hr := rectangle h hab ht hd
  rw [sum_comm,← add_sum_erase _ _ hm] at hr
  have hw' := mem_erase.mpr ⟨hne,(G.mem_neighborFinset b w).mpr hw⟩
  have hc := (single_le_sum (f:=fun i => miss G i w) (fun _ _ => Nat.zero_le _) hv).trans
    (single_le_sum (f:=fun j => ∑ i ∈ T, miss G i j) (fun _ _ => Nat.zero_le _) hw')
  omega

#print axioms rectangle
#print axioms saturated

end
end Erdos614.Witness

