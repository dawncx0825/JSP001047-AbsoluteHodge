module
public import Bridge.RelativeQuotient
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux Cell
open Disk.Layers.Front
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)

abbrev Ramified.main := P.fibers.baseChange (Sp.map Q.k.ψ)
abbrev Ramified.host := ((family (ambient M)).baseChange
  (Sp.map (travel P.F P.C))).baseChange (Sp.map Q.k.ψ)
abbrev Ramified.arrow : Q.main ⟶ Q.host :=
  SFT.Hom.baseChange (SFT.Hom.baseChange ((family (ambient M)).closedImm P.I)
    (Sp.map (travel P.F P.C))) (Sp.map Q.k.ψ)

theorem Ramified.admissible : Compatible (single Q.host) ∧ Compatible (single Q.main) := by
  have : Smooth (ambient M).π := (snc M).smooth
  have sy : Smooth (family (ambient M)).π := MorphismProperty.of_isPullback (P := @Smooth)
    ((ambient M).cart (Sp.map Polynomial.C)).pb inferInstance
  have py := IsProjective.of_isPullback ((ambient M).cart (Sp.map Polynomial.C)).pb (projective M)
  have sq := ((family (ambient M)).cart (Sp.map (travel P.F P.C))).pb
  have sq' := (((family (ambient M)).baseChange (Sp.map (travel P.F P.C))).cart
    (Sp.map Q.k.ψ)).pb
  have : Smooth Q.host.π := MorphismProperty.of_isPullback (P := @Smooth) sq'
    (MorphismProperty.of_isPullback (P := @Smooth) sq sy)
  have : IsProjective Q.host.π := IsProjective.of_isPullback sq' (IsProjective.of_isPullback sq py)
  have t := (P.fibers.cart (Sp.map Q.k.ψ)).pb
  have : Smooth Q.main.π := MorphismProperty.of_isPullback (P := @Smooth) t P.transverse.smooth
  have : IsProjective Q.main.π := IsProjective.of_isPullback t P.proj
  exact ⟨Disk.Projection.admissible,Disk.Projection.admissible⟩

structure Primitive (Q : Ramified P a) where
  rank : ℕ
  V : HodgeSystem 2 Q.C.W (Fin rank)
  out : (Q.R.tensor (HodgeSystem.tate 2 Q.C.W a)).Map V
  epi : out.Epi
  pol : V.IntegralVariation 0
  nil : IsNilpotent (Q.T.monC V - 1)
  ker : ∀ s v, Matrix.mulVec out.β v = 0 ↔ Restricted Q.arrow Q.m s v

theorem Ramified.primitive : Nonempty (Primitive Q) := by
  obtain ⟨x,y⟩ := Q.admissible
  obtain ⟨k,V,out,epi,pol,ker⟩ := relative_quotient Q.arrow x y Q.rail Q.pol
  exact ⟨⟨k,V,out,epi,pol,Cage.TangentialMarking.nil_epi out epi Q.nil,ker⟩⟩

#print axioms Ramified.admissible
#print axioms Ramified.primitive
end AbsoluteHodge.Bridge.Affine.Pencil
