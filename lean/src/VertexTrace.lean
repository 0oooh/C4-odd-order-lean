module

public import Marking

/-!
# Exact one-vertex recurrence for Erdős 614

A new vertex can repair every old degree-one vertex in a set if it sees all
of them. It cannot repair an isolated vertex. To create a forbidden set it
must also see at least two old vertices in total. This gives a test using
only the old graph and the proposed neighborhood, valid at every order.
-/

@[expose] public section
namespace Erdos614
open scoped Classical
open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)

/-- The complementary condition restricted to a specified host. -/
def SparseOn (U : Finset (Fin n)) : Prop :=
  ∀ t ⊆ U, t.card = k+2 → ∃ y ∈ t, countAt G t y ≤ 1

theorem sparseOn_univ_iff : SparseOn G k univ ↔ Sparse G k := by
  constructor
  · intro h t ht
    obtain ⟨x,hx,hdeg⟩ := h t (subset_univ t) ht
    refine ⟨⟨x,hx⟩,?_⟩
    rw [degree_eq_countAt]
    exact hdeg
  · intro h t _ ht
    obtain ⟨x,hdeg⟩ := h t ht
    rw [degree_eq_countAt] at hdeg
    exact ⟨x.val,x.prop,hdeg⟩

private theorem insert_test (T : Finset (Fin n)) (x : Fin n) (hx : x ∉ T) :
    (∃ y ∈ insert x T, countAt G (insert x T) y ≤ 1) ↔
      (∃ y ∈ T, countAt G T y = 0) ∨
      (∃ y ∈ T, countAt G T y = 1 ∧ ¬G.Adj x y) ∨
      countAt G T x ≤ 1 := by
  have update (y : Fin n) : countAt G (insert x T) y =
      (if G.Adj x y then 1 else 0) + countAt G T y := by
    unfold countAt
    rw [sum_insert hx,G.adj_comm y x]
  constructor
  · rintro ⟨y,hy,hdeg⟩
    rcases mem_insert.mp hy with rfl|hy
    · right; right
      rwa [countAt_self G T _ hx] at hdeg
    rw [update] at hdeg
    by_cases h : countAt G T y = 0
    · exact .inl ⟨y,hy,h⟩
    right; left
    split at hdeg
    · omega
    · exact ⟨y,hy,by omega,by assumption⟩
  · rintro (⟨y,hy,h⟩|⟨y,hy,h,hn⟩|h)
    · refine ⟨y,mem_insert_of_mem hy,?_⟩
      rw [update,h]
      split <;> decide
    · refine ⟨y,mem_insert_of_mem hy,?_⟩
      rw [update,h,ite_eq_right hn]
    · exact ⟨x,mem_insert_self _ _,by rwa [countAt_self G T x hx]⟩

/-- In a fixed graph, all new tests at x depend on (k+1)-sets in the old host. -/
theorem sparseOn_insert_iff (U : Finset (Fin n)) (x : Fin n) (hx : x ∉ U) :
    SparseOn G k (insert x U) ↔ SparseOn G k U ∧
      ∀ T ⊆ U, T.card = k+1 →
        (∃ y ∈ T, countAt G T y = 0) ∨
        (∃ y ∈ T, countAt G T y = 1 ∧ ¬G.Adj x y) ∨
        countAt G T x ≤ 1 := by
  constructor
  · intro h
    refine ⟨fun t ht => h t (ht.trans (subset_insert x U)),?_⟩
    intro T hT hc
    have hxT : x ∉ T := fun h => hx (hT h)
    exact (insert_test G T x hxT).mp
      (h _ (insert_subset_insert x hT) (by rw [card_insert_of_notMem hxT,hc]))
  · rintro ⟨old,check⟩ t ht hc
    by_cases hxt : x ∈ t
    · have sub : t.erase x ⊆ U := by
        intro y hy
        obtain ⟨hyx,hyt⟩ := mem_erase.mp hy
        exact (mem_insert.mp (ht hyt)).resolve_left hyx
      have ct : (t.erase x).card = k+1 := by rw [card_erase_of_mem hxt,hc]; omega
      have h := (insert_test G (t.erase x) x (notMem_erase _ _)).mpr (check _ sub ct)
      rwa [insert_erase hxt] at h
    · refine old t ?_ hc
      intro y hy
      exact (mem_insert.mp (ht hy)).resolve_left (fun e => hxt (e ▸ hy))

/-- The test on the proposed neighborhood S, entirely inside the old graph. -/
def TraceOK (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T.card = k+1 →
    (∃ y ∈ T, countAt G T y = 0) ∨
    (∃ y ∈ T, countAt G T y = 1 ∧ y ∉ S) ∨
    (T ∩ S).card ≤ 1

variable (S : Finset (Fin n))

def extensionAdj (x y : Fin (n+1)) : Prop :=
  Fin.cases (motive := fun _ => Prop)
    (Fin.cases (motive := fun _ => Prop) False (fun v => v ∈ S) y)
    (fun u => Fin.cases (motive := fun _ => Prop) (u ∈ S) (G.Adj u) y) x

/-- Extend at vertex 0. The old vertices are embedded by Fin.succ. -/
def extendVertex : SimpleGraph (Fin (n+1)) where
  Adj := extensionAdj G S
  symm := ⟨by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp [extensionAdj, G.adj_comm]⟩
  loopless := ⟨by
    intro x
    cases x using Fin.cases <;> simp [extensionAdj]⟩

@[simp] theorem extendVertex_succ (x y : Fin n) :
    (extendVertex G S).Adj x.succ y.succ ↔ G.Adj x y := by
  simp [extendVertex,extensionAdj]

@[simp] theorem extendVertex_zero (y : Fin n) :
    (extendVertex G S).Adj 0 y.succ ↔ y ∈ S := by
  simp [extendVertex,extensionAdj]

private theorem extend_count (T : Finset (Fin n)) (y : Fin n) :
    countAt (extendVertex G S) (T.image Fin.succ) y.succ = countAt G T y := by
  unfold countAt
  rw [sum_image (Fin.succ_injective _).injOn]
  simp

private theorem extend_trace (T : Finset (Fin n)) :
    countAt (extendVertex G S) (T.image Fin.succ) 0 = (T ∩ S).card := by
  unfold countAt
  rw [sum_image (Fin.succ_injective _).injOn]
  have e : T ∩ S = T.filter (fun y => y ∈ S) := by ext; simp
  rw [e,card_filter]
  simp

private theorem cover_succ :
    insert (0 : Fin (n+1)) ((univ : Finset (Fin n)).image Fin.succ) = univ := by
  ext x
  cases x using Fin.cases <;> simp

theorem extendVertex_edges :
    (extendVertex G S).edgeFinset.card = G.edgeFinset.card + S.card := by
  let U := (univ : Finset (Fin n)).image Fin.succ
  have hz : (0 : Fin (n+1)) ∉ U := by simp [U]
  have hm : mass (extendVertex G S) U = mass G univ := by
    unfold mass U
    rw [sum_image (Fin.succ_injective _).injOn]
    exact sum_congr rfl fun y _ => extend_count G S univ y
  have h := mass_insert (extendVertex G S) U 0 hz
  unfold U at h hm
  rw [cover_succ, hm, extend_trace, univ_inter, mass_univ, mass_univ] at h
  omega

private theorem forall_succ (q : ℕ) (P : Finset (Fin (n+1)) → Prop) :
    (∀ t ⊆ (univ : Finset (Fin n)).image Fin.succ, t.card = q → P t) ↔
      ∀ T : Finset (Fin n), T.card = q → P (T.image Fin.succ) := by
  constructor
  · intro h T hc
    exact h _ (image_mono Fin.succ (subset_univ T)) (by rwa [card_image_of_injective T (Fin.succ_injective n)])
  · intro h t ht hc
    have hz : 0 ∉ t := fun h => (by simp : (0 : Fin (n+1)) ∉
      (univ : Finset (Fin n)).image Fin.succ) (ht h)
    let T := univ.filter (fun y : Fin n => y.succ ∈ t)
    have e : T.image Fin.succ = t := by
      ext x
      cases x using Fin.cases <;> simp [T,hz]
    have hT : T.card = q := by
      rw [← card_image_of_injective T (Fin.succ_injective n),e,hc]
    exact e ▸ h T hT

/-- The original complementary condition after adding the prescribed edges. -/
theorem sparse_extendVertex_iff :
    Sparse (extendVertex G S) k ↔ Sparse G k ∧ TraceOK G k S := by
  rw [← sparseOn_univ_iff, ← cover_succ,
    sparseOn_insert_iff _ _ _ _ (by simp), ← sparseOn_univ_iff]
  unfold SparseOn TraceOK
  rw [forall_succ,forall_succ]
  simp only [exists_mem_image,extend_count,extendVertex_zero,extend_trace,subset_univ,
    forall_const]

/-- Every labeled graph of order n+1 arises by the same extension operation. -/
theorem extendVertex_surjective (H : SimpleGraph (Fin (n+1))) :
    ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)), extendVertex G S = H := by
  refine ⟨H.comap Fin.succ,univ.filter (fun y : Fin n => H.Adj 0 y.succ),?_⟩
  ext x y
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [extendVertex,extensionAdj,H.adj_comm]

/-- Exact recurrence for every attainable complementary edge count. -/
theorem edge_recurrence (n k m : ℕ) :
    (∃ H : SimpleGraph (Fin (n+1)), H.edgeFinset.card = m ∧ Sparse H k) ↔
      ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        G.edgeFinset.card + S.card = m ∧ Sparse G k ∧ TraceOK G k S := by
  constructor
  · rintro ⟨H,he,hs⟩
    obtain ⟨G,S,rfl⟩ := extendVertex_surjective H
    exact ⟨G,S,(extendVertex_edges G S).symm.trans he,(sparse_extendVertex_iff G k S).mp hs⟩
  · rintro ⟨G,S,he,hs⟩
    exact ⟨extendVertex G S,(extendVertex_edges G S).trans he,
      (sparse_extendVertex_iff G k S).mpr hs⟩

#print axioms Erdos614.sparseOn_insert_iff
#print axioms Erdos614.extendVertex_edges
#print axioms Erdos614.sparse_extendVertex_iff
#print axioms Erdos614.edge_recurrence
end Erdos614
