module
public import OddExactUpper
public import OddAffineCount

/-!
# Sharpness at an odd prime power and the induced-degree problem
-/

@[expose] public section
namespace Erdos614.Odd
open SimpleGraph
open scoped Classical
variable {q : ℕ}

theorem affine_free (K : Type) [Field K] : (cycleGraph 4).Free (Affine.graph K) := by
  rintro ⟨f⟩
  have a : (cycleGraph 4).Adj 0 1 := by decide
  have b : (cycleGraph 4).Adj 2 1 := by decide
  have c : (cycleGraph 4).Adj 0 3 := by decide
  have d : (cycleGraph 4).Adj 2 3 := by decide
  exact f.injective.ne (show (1 : Fin 4) ≠ 3 by decide)
    (Affine.unique (f.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
      (f.toHom.map_rel' a) (f.toHom.map_rel' b) (f.toHom.map_rel' c) (f.toHom.map_rel' d))

theorem affine_lower (K : Type) [Field K] [Fintype K] [NeZero (2 : K)]
    (hk : Fintype.card K = q) :
    q*(q+1)^2/2 ≤ extremalNumber (q^2+q) (cycleGraph 4) + q := by
  have le := card_edgeFinset_le_extremalNumber (affine_free K)
  have count : Fintype.card (Affine.Vertex K) = q^2+q := by simp [Affine.Vertex,hk,pow_two]
  rw [count] at le
  have e := Affine.edges K
  rw [hk] at e
  omega

theorem odd_lower (hp : IsPrimePow q) (odd : q%2=1) :
    q*(q+1)^2/2 ≤ extremalNumber (q^2+q) (cycleGraph 4) + q := by
  obtain ⟨p,n,prime,pos,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let : Fact p.Prime := ⟨prime⟩
  let := Fintype.ofFinite (GaloisField p n)
  have : NeZero (2 : GaloisField p n) := by
    constructor
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp (by simpa)
    have pe : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) prime.two_le
    have dv : 2 ∣ p^n := dvd_pow (by rw [pe]) pos.ne'
    exact absurd (Nat.mod_eq_zero_of_dvd dv) (by omega)
  apply affine_lower (GaloisField p n)
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n pos.ne']

theorem odd_exact (hp : IsPrimePow q) (odd : q%2=1) (hq : 10^100 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) = q*(q+1)^2/2 - q := by
  have := le_antisymm (Small.odd_upper q odd hq) (odd_lower hp odd)
  omega

theorem induced_odd_lower (odd : q%2=1) (hq : 10^100 ≤ q)
    (G : SimpleGraph (Fin (q^2+q)))
    (property : ∀ s : Finset (Fin (q^2+q)), s.card = 2+2 →
      ∃ v : s, 2 ≤ (G.induce (s : Set (Fin (q^2+q)))).degree v) :
    (q^2+q).choose 2 + q ≤ G.edgeFinset.card + q*(q+1)^2/2 := by
  have le := (fixed_two (q^2+q)).2 (show G.edgeFinset.card ∈ _ from ⟨G,rfl,property⟩)
  have h := Small.odd_upper q odd hq
  omega

theorem induced_exact (hp : IsPrimePow q) (odd : q%2=1) (hq : 10^100 ≤ q) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin (q^2+q)), G.edgeFinset.card = m ∧
      ∀ s : Finset (Fin (q^2+q)), s.card = 2+2 →
        ∃ v : s, 2 ≤ (G.induce (s : Set (Fin (q^2+q)))).degree v}
      ((q^2+q).choose 2 - (q*(q+1)^2/2 - q)) := by
  rw [← odd_exact hp odd hq]
  exact fixed_two _

#print axioms affine_free
#print axioms affine_lower
#print axioms odd_lower
#print axioms odd_exact
#print axioms induced_odd_lower
#print axioms induced_exact
end Erdos614.Odd
