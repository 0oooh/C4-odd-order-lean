module

public import Marking
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# The fixed slice k = 2 of Erdős 614

Four vertices support minimum degree two exactly when they contain a
four-cycle. Extra diagonals are allowed. This recovers the Ma–Tang
reduction with the extremal number and the cycle graph from Mathlib.
-/

public section
namespace Erdos614
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

private theorem cycle_copy {a b c d : Fin n} (ac : a ≠ c) (bd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    (cycleGraph 4).IsContained G := by
  let f : Fin 4 → Fin n := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, ac,ac.symm,bd,bd.symm,ab.ne,bc.ne,cd.ne,da.ne,
        ab.ne.symm,bc.ne.symm,cd.ne.symm,da.ne.symm] at h ⊢
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd h (by decide)
    | exact ab
    | exact ab.symm
    | exact bc
    | exact bc.symm
    | exact cd
    | exact cd.symm
    | exact da
    | exact da.symm

private theorem support_has_cycle {s : Finset (Fin n)} (hc : s.card = 4)
    (h : ∀ v ∈ s, 2 ≤ countAt G s v) : (cycleGraph 4).IsContained G := by
  have two (v x y : Fin n) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
      (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) : G.Adj v x ∨ G.Adj v y := by
    by_contra! p
    have sub : ({v,x,y} : Finset _) ⊆ s := by
      exact insert_subset hv (insert_subset hx (singleton_subset_iff.mpr hy))
    have ht : (s.filter fun z => G.Adj v z) ⊆ s \ {v,x,y} := by
      intro z hz
      obtain ⟨hz,adj⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨hz,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact adj.ne rfl
      · exact p.1 adj
      · exact p.2 adj
    have hs := card_le_card ht
    rw [card_sdiff_of_subset sub,hc,card_insert_of_notMem (by simp [vx,vy]),card_pair xy] at hs
    have hv' := h v hv
    rw [countAt_filter] at hv'
    exact absurd (hv'.trans hs) (by decide)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp hc
  have ha := two a b c (by simp) (by simp) (by simp) ab ac bc
  have ha' := two a b d (by simp) (by simp) (by simp) ab ad bd
  have ha'' := two a c d (by simp) (by simp) (by simp) ac ad cd
  have hb := two b a c (by simp) (by simp) (by simp) ab.symm bc ac
  have hb' := two b a d (by simp) (by simp) (by simp) ab.symm bd ad
  have hb'' := two b c d (by simp) (by simp) (by simp) bc bd cd
  have hc' := two c a d (by simp) (by simp) (by simp) ac.symm cd ad
  have hc'' := two c b d (by simp) (by simp) (by simp) bc.symm cd bd
  have hd := two d a c (by simp) (by simp) (by simp) ad.symm cd.symm ac
  have hd' := two d b c (by simp) (by simp) (by simp) bd.symm cd.symm bc
  have hd'' := two d a b (by simp) (by simp) (by simp) ad.symm bd.symm ab
  by_cases e : G.Adj a b
  · by_cases f : G.Adj c d
    · by_cases g : G.Adj b c ∧ G.Adj d a
      · exact cycle_copy G ac bd e g.1 f g.2
      · exact cycle_copy G ad bc e (by grind [SimpleGraph.Adj.symm])
          f.symm (by grind [SimpleGraph.Adj.symm])
    · exact cycle_copy G ab cd (hc'.resolve_right f).symm (hc''.resolve_right f)
        (hd'.resolve_right (mt Adj.symm f)).symm (hd.resolve_right (mt Adj.symm f))
  · exact cycle_copy G ab cd (ha.resolve_left e) (hb.resolve_left (mt Adj.symm e)).symm
      (hb'.resolve_left (mt Adj.symm e)) (ha'.resolve_left e).symm

theorem sparse_two_iff : Sparse G 2 ↔ (cycleGraph 4).Free G := by
  constructor
  · rintro hs ⟨f⟩
    let s := univ.image f.toHom
    have hc : s.card = 2 + 2 := by
      unfold s
      rw [card_image_of_injective _ f.injective]
      simp
    obtain ⟨v,hv⟩ := hs s hc
    rw [degree_eq_countAt,countAt_filter] at hv
    obtain ⟨i,_,hi⟩ := mem_image.mp v.prop
    have pair : ∀ i : Fin 4, ∃ j l : Fin 4, j ≠ l ∧ (cycleGraph 4).Adj i j ∧
        (cycleGraph 4).Adj i l := by decide
    obtain ⟨j,l,hjl,hj,hl⟩ := pair i
    change f i = v.val at hi
    have sub : ({f j,f l} : Finset _) ⊆ s.filter fun z => G.Adj v.val z := by
      rw [← hi]
      exact insert_subset (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j),f.toHom.map_rel' hj⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr
          ⟨mem_image_of_mem _ (mem_univ l),f.toHom.map_rel' hl⟩))
    have hle := card_le_card sub
    have hne : f j ≠ f l := f.injective.ne hjl
    rw [card_pair hne] at hle
    exact absurd (hle.trans hv) (by decide)
  · intro h s hc
    by_contra! hh
    apply h
    apply support_has_cycle G hc
    intro v hv
    have h' := hh ⟨v,hv⟩
    rw [degree_eq_countAt] at h'
    exact h'

theorem fixed_two (n : ℕ) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
      ∀ s : Finset (Fin n), s.card = 2+2 →
        ∃ v : s, 2 ≤ (G.induce (s : Set (Fin n))).degree v}
      (n.choose 2 - extremalNumber n (cycleGraph 4)) := by
  apply minimum_of_maximum
  constructor
  · have hn : cycleGraph 4 ≠ ⊥ := by
      intro h
      have he : (cycleGraph 4).Adj 0 1 := by decide
      rw [h] at he
      exact he
    obtain ⟨H,inst,h⟩ := exists_isExtremal_free (V := Fin n) hn
    refine ⟨H,?_,(sparse_two_iff H).mpr h.1⟩
    have e := card_edgeFinset_of_isExtremal_free h
    rw [Fintype.card_fin] at e
    convert e using 2
    congr 1
    exact Subsingleton.elim _ _
  · rintro _ ⟨H,rfl,h⟩
    simpa using card_edgeFinset_le_extremalNumber ((sparse_two_iff H).mp h)

#print axioms Erdos614.sparse_two_iff
#print axioms Erdos614.fixed_two
end Erdos614
