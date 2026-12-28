module
public import Bridge.AffineAssembly
public import Bridge.OrbitRealLocal
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! The original projective panel itself in degree 2p, at any specified
preliminary passage. No assumed cusp realization or product formula. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2000000

variable {V H : Hall} {Y : QP V.A} {d p n : ℕ}
    {b : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ))}
    {X : Panel 2 V (Fin n)}

theorem projective_cut (proj : Y.Proj) (dim : Y.Dim d)
    (hm : b.DefinesRail X.toHodgeSystem) (F : Pass H V) :
    ∃ (D : Hall) (f : Pass D H) (A : SchFT D.A) (l : ℕ)
      (u : Marking D (Fin l) (Cell.single A) (2*(p:ℤ))) (R : HodgeSystem 2 D (Fin l))
      (g : (X.pull (F.comp f)).toHodgeSystem.Map R),
      f.Pointed ∧ Function.Injective D.a ∧ Smooth A.π ∧ IsAffine A.X ∧
      (∀ y, A.π.rdim y = 2*p) ∧ Compatible (Cell.single A) ∧ u.Lattice ∧
      u.DefinesRail R ∧ R.Integral ∧ R.BettiIntegral ∧ g.Mono := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let Z := asSFT Y
  have : Smooth Z.π := Y.smooth
  have : IsProjective Z.π := asSFT_projective Y proj
  have dz : ∀ z, Z.π.rdim z = d :=
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim (f := Z.π) (n := d)).mp dim |>.2
  let T := Z.baseChange (Sp.map F.ψ)
  let x := Z.cart (Sp.map F.ψ)
  have sm : Smooth T.π := MorphismProperty.of_isPullback (P := @Smooth) x.pb inferInstance
  have pr : IsProjective T.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) x.pb inferInstance
  have : IsQuasiProjective T.π := ((isProjective_iff T.π).mp pr).1
  have dt (y : T.X) : T.π.rdim y = d :=
    (Scheme.Hom.rdim_baseChange x.pb y).trans (dz _)
  have fp : IsFP T.π := by constructor
  obtain ⟨S⟩ := pure_over T (2*p) fp dt
  have hc := Cell.Along.isCart_singleCart x
  have hz := (geometric_source Y proj).compatible
  obtain ⟨m,h⟩ := BettiMarkingLaws.pull b F _ hc
  have hs := MarkedGeneratorLaws.rail_pull hz hc h hm
  obtain ⟨l,u,R,g,lat,rail,j,k,mono,_⟩ := S.detect (hz.pull hc) hs (by omega)
  refine ⟨S.D,S.F,S.A,l,u,R,?_⟩
  rw [Panel.pull_comp]
  exact ⟨g,S.pt,S.faithful,S.smooth,S.affine,S.dim,S.good,lat,rail,j,k,mono⟩

#print axioms projective_cut
end AbsoluteHodge.Bridge.RankTest
