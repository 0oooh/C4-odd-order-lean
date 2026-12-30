module

public import OddSingleMiss

/-!
# The two-low-neighbor relation in the far branch

A high row with exactly two low neighbors, both of deficiency one,
represents an auxiliary edge. Its unique missing vertex is forced by
either endpoint with two or more high misses.
-/

@[expose] public section
namespace Erdos614.Odd.Cover
open Finset
open scoped Classical

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {i j y z w w' v v' : Fin n}

/-- Row i represents the auxiliary edge joining y and w. -/
structure Twin (G : SimpleGraph (Fin n)) (q : ℕ) (i y w : Fin n) : Prop where
  full : G.degree i = q+1
  left : G.Adj i y
  right : G.Adj i w
  ne : y ≠ w
  deg_left : G.degree y = q
  deg_right : G.degree w = q
  rest : ∀ a, G.Adj i a → a ≠ y → a ≠ w → G.degree a = q+1

theorem Twin.swap (h : Twin G q i y w) : Twin G q i w y :=
  ⟨h.full, h.right, h.left, h.ne.symm, h.deg_right, h.deg_left,
    fun a ha haw hay => h.rest a ha hay haw⟩

theorem Twin.partner_eq (h : Twin G q i y w) (h' : Twin G q i y w') : w = w' := by
  by_contra ne
  have := h.rest w' h'.right h'.ne.symm (Ne.symm ne)
  have := h'.deg_right
  omega

private theorem common_eq (free : Sparse G 2) (hyz : y ≠ z)
    (hyi : G.Adj y i) (hzi : G.Adj z i) (hyj : G.Adj y j) (hzj : G.Adj z j) : i = j := by
  have h : (G.commonNeighbors y z).toFinset.card ≤ 1 := by
    rw [Set.toFinset_card]
    exact codegree_bound G (by decide) free hyz
  exact card_le_one.mp h i (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hyi,hzi⟩))
    j (Set.mem_toFinset.mpr (G.mem_commonNeighbors.mpr ⟨hyj,hzj⟩))

theorem Twin.row_eq (h : Twin G q i y w) (free : Sparse G 2)
    (h' : Twin G q j y w) : i = j :=
  common_eq free h.ne h.left.symm h.right.symm h'.left.symm h'.right.symm

theorem Twin.mass (h : Twin G q i y w) (free : Sparse G 2) (hn : n = q^2+q) :
    u G i = 1 := by
  have hy := (G.mem_neighborFinset i y).mpr h.left
  have hw := mem_erase.mpr ⟨h.ne.symm, (G.mem_neighborFinset i w).mpr h.right⟩
  have hr : (∑ a ∈ ((G.neighborFinset i).erase y).erase w, delta G q a) = 0 := by
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨haw,hay,ha'⟩ : a ≠ w ∧ a ≠ y ∧ G.Adj i a := by simpa using ha
    rw [delta, h.rest a ha' hay haw]
    simp
  rw [row G q free (by simpa [pow_two] using hn), ← add_sum_erase _ _ hy,
    ← add_sum_erase _ _ hw, hr]
  simp [delta, h.full, h.deg_left, h.deg_right]

theorem Twin.unique_miss (h : Twin G q i y w) (free : Sparse G 2) (hn : n = q^2+q) :
    ∃! v, U G i v = 1 := by
  have total : (∑ x, U G i x) = 1 := h.mass free hn
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (by rw [total]; decide :
    (∑ x, U G i x) ≠ 0)
  have hv1 : U G i v = 1 := by
    simp only [U, Matrix.of_apply, Witness.miss] at hv ⊢
    omega
  refine ⟨v, hv1, ?_⟩
  intro a ha
  by_contra hne
  rw [← add_sum_erase _ _ (mem_univ v)] at total
  have hle := single_le_sum (f := U G i) (fun z _ => U_nonneg G i z)
    (mem_erase.mpr ⟨hne, mem_univ a⟩)
  rw [ha] at hle
  omega

/-- Every high miss of an endpoint sees the unique miss of the row. -/
theorem Twin.miss_adj (h : Twin G q i y w) (free : Sparse G 2) (hn : n = q^2+q)
    (hv : U G i v = 1) (hz : z ∈ highMiss G q y) : G.Adj z v := by
  obtain ⟨dz,hm⟩ := (mem_filter.mp hz).2
  have comm := commutator G q free i z
  have same : delta G q z = delta G q i := by rw [delta, delta, dz, h.full]
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    same, sub_self, mul_zero, sub_eq_zero] at comm
  have hle := single_le_sum (f := fun a => U G a z) (fun a _ => U_nonneg G a z)
    ((G.mem_neighborFinset i y).mpr h.left)
  rw [comm] at hle
  obtain ⟨a,ha,ha'⟩ := exists_ne_zero_of_sum_ne_zero (by
    have := U_nonneg G y z
    omega : (∑ a ∈ G.neighborFinset z, U G i a) ≠ 0)
  have ha1 : U G i a = 1 := by
    simp only [U, Matrix.of_apply, Witness.miss] at ha' ⊢
    omega
  rw [← (h.unique_miss free hn).unique ha1 hv]
  exact (G.mem_neighborFinset z a).mp ha

/-- The missing vertices of two representing rows agree at a heavy endpoint. -/
theorem Twin.heavy_miss_eq (h : Twin G q i y w) (free : Sparse G 2) (hn : n = q^2+q)
    (heavy : 2 ≤ (highMiss G q y).card) (h' : Twin G q j y w')
    (hv : U G i v = 1) (hv' : U G j v' = 1) : v = v' := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp heavy
  exact common_eq free hab (h.miss_adj free hn hv ha) (h.miss_adj free hn hv hb)
    (h'.miss_adj free hn hv' ha) (h'.miss_adj free hn hv' hb)

/-- Once a heavy endpoint has any representing row, one vertex is
the unique miss of every representing row at that endpoint. -/
theorem Twin.heavy_common (h : Twin G q i y w) (free : Sparse G 2) (hn : n = q^2+q)
    (heavy : 2 ≤ (highMiss G q y).card) :
    ∃! v, ∀ j w', Twin G q j y w' → U G j v = 1 := by
  obtain ⟨v,hv,-⟩ := h.unique_miss free hn
  refine ⟨v, ?_, fun a ha => (h.unique_miss free hn).unique (ha i w h) hv⟩
  intro j w' h'
  obtain ⟨a,ha,-⟩ := h'.unique_miss free hn
  rw [h.heavy_miss_eq free hn heavy h' hv ha, ha]

/-- If both endpoints share neighbors with z, the representing row
must meet a high vertex that z misses. -/
theorem Twin.conflict (h : Twin G q i y w) (free : Sparse G 2)
    (dz : G.degree z = q) (hyz : y ≠ z) (hwz : w ≠ z)
    (hy : U G y z = 0) (hw : U G w z = 0) :
    ∃ a ∈ highMiss G q z, G.Adj i a := by
  have hiz : ¬ G.Adj i z := by
    intro adj
    have := h.rest z adj hyz.symm hwz.symm
    omega
  have diff : delta G q z - delta G q i = 1 := by
    simp [delta, dz, h.full]
  have comm := commutator G q free i z
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply,
    SimpleGraph.adjMatrix_apply, ite_eq_right hiz, sub_zero, diff, one_mul] at comm
  have nonneg : 0 ≤ ∑ a ∈ G.neighborFinset z, U G i a :=
    sum_nonneg fun a _ => U_nonneg G i a
  obtain ⟨a,ha,ha'⟩ := exists_ne_zero_of_sum_ne_zero (by
    omega : (∑ a ∈ G.neighborFinset i, U G a z) ≠ 0)
  have hai := (G.mem_neighborFinset i a).mp ha
  have hay : a ≠ y := by rintro rfl; contradiction
  have haw : a ≠ w := by rintro rfl; contradiction
  exact ⟨a, mem_filter.mpr ⟨mem_univ _, h.rest a hai hay haw,
    by rw [U_symm]; exact ha'⟩, hai⟩

/-- Two distinct partners of y that share neighbors with the light
vertex z force y and z to have disjoint open neighborhoods. -/
theorem Twin.light_pair (h : Twin G q i y w) (free : Sparse G 2)
    (h' : Twin G q j y w') (dz : G.degree z = q)
    (light : (highMiss G q z).card ≤ 1) (hyz : y ≠ z) (ne : w ≠ w')
    (hwz : w ≠ z) (hw'z : w' ≠ z)
    (hw : ∃ a, G.Adj w a ∧ G.Adj z a) (hw' : ∃ a, G.Adj w' a ∧ G.Adj z a) :
    Disjoint (G.neighborSet y) (G.neighborSet z) := by
  refine Set.disjoint_left.mpr fun a hay haz => ?_
  have hy := (U_zero_iff hyz).mpr ⟨a,hay,haz⟩
  obtain ⟨b,hb,hib⟩ := h.conflict free dz hyz hwz hy ((U_zero_iff hwz).mpr hw)
  obtain ⟨c,hc,hjc⟩ := h'.conflict free dz hyz hw'z hy ((U_zero_iff hw'z).mpr hw')
  have he := card_le_one.mp light b hb c hc
  subst c
  have hyb : y ≠ b := by
    have := h.deg_left
    have := (mem_filter.mp hb).2.1
    rintro rfl
    omega
  have hij := common_eq free hyb h.left.symm hib.symm h'.left.symm hjc.symm
  subst j
  exact ne (h.partner_eq h')

/-- The cardinality form works for an arbitrary set of common partners. -/
theorem light_pair (free : Sparse G 2) (dz : G.degree z = q) (hyz : y ≠ z)
    (light : (highMiss G q z).card ≤ 1) {T : Finset (Fin n)} (many : 2 ≤ T.card)
    (partners : ∀ w ∈ T, w ≠ z ∧ (∃ i, Twin G q i y w) ∧
      ∃ a, G.Adj w a ∧ G.Adj z a) :
    Disjoint (G.neighborSet y) (G.neighborSet z) := by
  obtain ⟨w,hw,w',hw',ne⟩ := one_lt_card.mp many
  obtain ⟨hwz,⟨i,h⟩,a⟩ := partners w hw
  obtain ⟨hw'z,⟨j,h'⟩,a'⟩ := partners w' hw'
  exact h.light_pair free h' dz light hyz ne hwz hw'z a a'

#print axioms Twin.swap
#print axioms Twin.partner_eq
#print axioms Twin.row_eq
#print axioms Twin.mass
#print axioms Twin.unique_miss
#print axioms Twin.miss_adj
#print axioms Twin.heavy_miss_eq
#print axioms Twin.heavy_common
#print axioms Twin.conflict
#print axioms Twin.light_pair
#print axioms light_pair

end Erdos614.Odd.Cover
