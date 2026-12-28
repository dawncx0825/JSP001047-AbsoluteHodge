module
public import Bridge.FiberOrbit
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! The original rational Hodge class on the canonical scheme base change.
The chosen algebraic closure is equipped with the structure map determined
by the specified complex embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence MumfordTate.Spec
variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π) (hp : IsProjective X.π)
    (j : ℕ)
local notation "m" => (2*(j:ℤ))
local notation "C" => Cell.single X
local notation "q" => qbarComplex.toRingHom

section
variable [Algebra K Qbar] [IsAlgClosure K Qbar]
local notation "b" => algebraMap K Qbar

def GeometricFinite (s : K →+* ℂ) (e : arch b = s)
    (v : (C).HB (Sp.pt s) ℚ m) : Prop :=
  let c := X.cart (Sp.map b)
  let u := Cell.Along.singleCart c
  let ht : (Sp.map b).pt (Sp.pt q) = Sp.pt s := by rw [Sp.map_pt,Sp.toRingHom_pt]; exact congrArg Sp.pt e
  (Set.range fun τ : Gal(Qbar/K) =>
    fiberCharacter two j (s := s) (t := q) e τ •
      (galoisAlong (Cell.Along.isCart_singleCart c) τ).pullET two m
        (u.etLift two m ht v)).Finite

include hs hp in
theorem geometric_finite (s : K →+* ℂ) (e : arch b = s)
    (v : (C).HB (Sp.pt s) ℚ m)
    (hv : (C).castB (Sp.pt s) m ℚ ℂ v ∈ (C).F s m j) :
    GeometricFinite X j s e v := by
  subst s
  let c := X.cart (Sp.map b)
  have smooth := MorphismProperty.of_isPullback (P := @Smooth) c.pb hs
  have proj := MorphismProperty.of_isPullback (P := @IsProjective) c.pb hp
  have ht : (Sp.map b).pt (Sp.pt q) = Sp.pt (arch b) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
  exact dyadic_fiber_orbit (X := X) (Y := X.baseChange (Sp.map b))
    c.hom c.over hs hp smooth proj (Cell.Along.isCart_singleCart c) j ht v hv

end

variable [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →ₐ[ℚ] ℂ)

theorem closure_at :
    letI : Algebra K Qbar := (point s).toRingHom.toAlgebra
    IsAlgClosure K Qbar := by
  let : Algebra K Qbar := (point s).toRingHom.toAlgebra
  let : IsScalarTower ℚ K Qbar :=
    IsScalarTower.of_algebraMap_eq fun x => ((point s).commutes x).symm
  exact ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩

include hs hp in
theorem hodge_geometric_orbit (v : Betti (C) m s) (hv : Hodge X j s v) :
    letI : Algebra K Qbar := (point s).toRingHom.toAlgebra
    letI : IsAlgClosure K Qbar := closure_at s
    GeometricFinite X j s.toRingHom (arch_point s) v := by
  let : Algebra K Qbar := (point s).toRingHom.toAlgebra
  let : IsAlgClosure K Qbar := closure_at s
  exact geometric_finite X hs hp j s.toRingHom (arch_point s) v hv

end AbsoluteHodge.Bridge
