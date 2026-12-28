module
public import Bridge.OrbitRealColumns
public import Bridge.Spread
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels

/-! Compatibility of the geometric fiber comparison with a change of
coefficients and the actual cartesian fiber above a specified embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Common.Analytic

variable {R : Type} [CommRing R] (Y : QP R) (s : R →+* ℂ)
    (K : Type) [CommRing K] (n : ℤ)

def fiberK :
    (Cell.single (asSFT Y)).HB (Sp.pt s) K n ≃ₗ[K] (Y.B s K).slice n :=
  (Cell.singleB (Sp.pt s) K n (asSFT Y)).trans
    ((LinearEquiv.ofBijective (Betti.pullH K (fiberMap Y s) n)
      (Betti.pullH_bijective K _ (asSFTHomeo Y s).isHomeomorph n)).trans
      (Cubical.bettiLinear (Y.pt s) K n).symm)

theorem fiberK_read (w : (Cell.single (asSFT Y)).HB (Sp.pt s) K n) :
    Cubical.bettiLinear (Y.pt s) K n (fiberK Y s K n w) =
      Betti.pullH K (fiberMap Y s) n (Cell.singleB (Sp.pt s) K n (asSFT Y) w) := by
  unfold fiberK
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem fiberK_coeff {L : Type} [CommRing L] (u : K →+ L)
    (w : (Cell.single (asSFT Y)).HB (Sp.pt s) K n) :
    fiberK Y s L n ((Cell.single (asSFT Y)).postS (SFT.anFunctor (Sp.pt s)) n u w) =
      (Sing.bCoeff _ u).slice n (fiberK Y s K n w) := by
  apply (Cubical.bettiLinear (Y.pt s) L n).injective
  rw [fiberK_read,Cubical.bettiLinear_coeff,fiberK_read]
  have he := Cell.singleS_postS (SFT.anFunctor (Sp.pt s)) K u w
  change Cell.singleB (Sp.pt s) L n (asSFT Y) _ = _ at he
  rw [he]
  exact Cx.square_H_apply (Betti.post_pull u (fiberMap Y s)).symm _

theorem fiberK_cast (w : (Cell.single (asSFT Y)).HB (Sp.pt s) ℚ n) :
    fiberK Y s ℂ n ((Cell.single (asSFT Y)).castB (Sp.pt s) n ℚ ℂ w) =
      (Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice n (fiberRead Y s n w) :=
  fiberK_coeff Y s ℚ n (algebraMap ℚ ℂ).toAddMonoidHom w

local notation "idC" => RingHom.id ℂ

def actualFiber : Cell.Along (Cell.single (asSFT (Y.bc s)))
    (Cell.single (asSFT Y)) (Sp.map s) :=
  Cell.Along.single _ (Y.space.bcProj s) (Y.space.isPullback_bc s).w

theorem actualFiber_cart : (actualFiber Y s).IsCart :=
  Cell.Along.isCart_single _ _ _ (Y.space.isPullback_bc s)

theorem actualFiber_point : (Sp.map s).pt (Sp.pt idC) = Sp.pt s := Geo.hol_pt_comp rfl

theorem fiberK_cart (w : (Cell.single (asSFT Y)).HB (Sp.pt s) K n) :
    fiberK (Y.bc s) idC K n ((actualFiber Y s).pullB K n (actualFiber_point s) w) =
      fiberK Y s K n w := by
  let a := SFT.anAlong (X := asSFT (Y.bc s)) (Y := asSFT Y) (Sp.map s)
    (actualFiber_point s) (Y.space.bcProj s) (Y.space.isPullback_bc s).w
  have he : a.comp (fiberMap (Y.bc s) idC) = fiberMap Y s := by
    ext1 x
    exact Subtype.ext (Scheme.pt.ext (Sch.probe_bc s idC x))
  apply (Cubical.bettiLinear (Y.pt s) K n).injective
  erw [fiberK_read (Y.bc s) idC,fiberK_read Y s]
  have e := Cell.Along.singleB_pullB (X := asSFT (Y.bc s)) (Y := asSFT Y)
    K n (actualFiber_point s) (Y.space.bcProj s) (Y.space.isPullback_bc s).w w
  unfold actualFiber
  rw [e,← LinearMap.comp_apply,← Betti.pullH_comp,he]

end AbsoluteHodge.Bridge.Disk
