module
public import Bridge.CurveStage
public import Bridge.CurveBase
public import Bridge.LiftTower

/-! A marked relative curve model and the exact monodromy condition on it. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  {K : Type} [Field K] [Algebra k K]

theorem curve_spread (hd : Algebra.trdeg k K = 1)
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (a : k →+* R)
      (_ : (Sch.spec a).IsAffineCurve) (_ : a.Smooth)
      (j : (Sch.spec a).pt (algebraMap k K)), Function.Injective j.1 ∧
      ∃ (Z : QP R), Z.Proj ∧ Nonempty (Z.bc j.1 ≅ asQP Y hs hp) := by
  obtain ⟨_,_,_,_,_⟩ := line_field k K hd
  obtain ⟨R,_,_,_,_,j,hj,Z,hZ,e⟩ := etale_model k[X] (FractionRing k[X]) Y hs hp
  let a := (algebraMap k[X] R).comp (algebraMap k k[X])
  have hc := curve_isAffineCurve k R
  have hs' : Smooth (Sch.spec a).scheme.hom := by
    have := hc.smoothDim
    exact SmoothOfRelativeDimension.smooth 1 _
  have ha : a.Smooth := (Sch.smooth_spec_hom a).mp hs'
  have he : j.toRingHom.comp a = algebraMap k K := by
    rw [IsScalarTower.algebraMap_eq k k[X] K]
    exact RingHom.ext fun x => j.commutes _
  exact ⟨R,_,inferInstance,a,hc,ha,⟨j.toRingHom,he⟩,hj,Z,hZ,e⟩

end AbsoluteHodge.Bridge
