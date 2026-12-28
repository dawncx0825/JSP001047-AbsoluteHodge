module
public import Bridge.ReadingMatrix
public import Bridge.ReadingCart
public import Bridge.ReadingLift

/-! Arithmetic Poincaré duality on a marked pair over an arbitrary
ring with a complex point. The auxiliary field is the actual fixed
field of the given automorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups MumfordTate Arith.Local
open PeriodRelations.FiniteMeasurement
open Betti SFT
set_option maxHeartbeats 1900000
variable {I : Type} [DecidableEq I] [Fintype I] {i l : ℤ}
    {σ : GalC} (p : Nat.Primes)
    [ArtinKit] [AnRegular] [Poincare] [KunB]

section
variable {k : Type} [Field k] {s : k →+* ℂ} (h : ∀ x, σ (s x) = s x)
    {D X U : SchFT k} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}

theorem field_pair (P : PDPair b j d) (e : i+l=2*d)
    (a : (single U).BBasis s i I) (c : (Cell.pair b).BBasis s l I)
    (read : ∀ r t, dualPairB (Sp.pt s) ℚ b j d e (a r) (c t) = (1 : Matrix I I ℚ) r t)
    {M N : Matrix I I ℚ_[p]}
    (ha : Carries (source h) (target s) M a)
    (hc : Carries (source h) (target s) N c) :
    Mᵀ * N = (((cycQ p (galCRes σ)).val : ℚ_[p])⁻¹ ^ d) • (1 : Matrix I I ℚ_[p]) := by
  have m : M = (relay p h a a).val :=
    ha.unique (fun f => expresses p h f a a) a.formsBasis
  have n : N = (relay p h c c).val :=
    hc.unique (fun f => expresses p h f c c) c.formsBasis
  have w := pairing p h P e a c 1 read
  dsimp only at w
  rw [Matrix.map_one, Matrix.mul_one] at w <;> try simp
  rw [m,n]
  apply Matrix.map_injective (stdEmb p).injective
  beta_reduce
  rw [Matrix.map_mul]
  refine w.trans ?_
  ext r t
  by_cases u : r = t <;> simp [Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,u]

end
section
variable {R : Type} [CommRing R] {q : R →+* ℂ}
    {D X U : SchFT R} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}

theorem marked_pair (h : ∀ x, σ (q x) = q x)
    (P : PDPair b j d) (e : i+l=2*d)
    (a : Basis I ℚ ((single U).HB (Sp.pt q) ℚ i))
    (c : Basis I ℚ ((Cell.pair b).HB (Sp.pt q) ℚ l))
    (read : ∀ r t, dualPairB (Sp.pt q) ℚ b j d e (a r) (c t) = (1 : Matrix I I ℚ) r t)
    {M N : Matrix I I ℚ_[p]}
    (ha : Carries (before h) (afterPt q) M a)
    (hc : Carries (before h) (afterPt q) N c) :
    Mᵀ * N = (((cycQ p (galCRes σ)).val : ℚ_[p])⁻¹ ^ d) • (1 : Matrix I I ℚ_[p]) := by
  let K := σ.toRingHom.eqLocusField (RingHom.id ℂ)
  let s : K →+* ℂ := K.subtype
  let v : R →+* K := q.codRestrict K h
  have hs : ∀ x, σ (s x) = s x := fun x => x.property
  have cv : Sp.map s ≫ Sp.map v = Sp.map q :=
    (Sp.map_comp ..).symm.trans (congrArg Sp.map (show s.comp v = q by ext; rfl))
  have r : (Sp.map v).pt (Sp.pt s) = Sp.pt q := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show s.comp v = q by ext; rfl)
  let f := Sp.map v
  let A := Along.singleCart (U.cart f)
  let C := Along.pairCart _ _ _ _ (SFT.comm_baseChange b f)
  let aa := a.map ((Along.isCart_singleCart (U.cart f)).pullBEquiv ℚ i r)
  let cc := c.map ((Along.isCart_pairCart (SFT.comm_baseChange b f)).pullBEquiv ℚ l r)
  refine field_pair p hs (P.of_cart (SFT.comm_baseChange b f) (SFT.comm_baseChange j f))
    e aa cc ?_ ?_ ?_
  · intro x y
    simp only [aa,cc,Basis.map_apply,Along.IsCart.pullBEquiv_apply]
    exact (pair_cart P (SFT.comm_baseChange b f) (SFT.comm_baseChange j f) r e _ _).trans
      (read x y)
  · intro Z u
    exact ha.pull A cv r (source hs) (target s) u
  · intro Z u
    exact hc.pull C cv r (source hs) (target s) u

#print axioms field_pair
#print axioms marked_pair
end
end AbsoluteHodge.Bridge.Affine.Reading
