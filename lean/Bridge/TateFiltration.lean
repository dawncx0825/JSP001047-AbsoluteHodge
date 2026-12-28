module
public import Bridge.TateConstancy
public import Bridge.OrbitRealFiber
public import Bridge.BasisTwist
public import Bridge.OrbitRealPure
public import Bridge.RationalMeasurement
import OAI.NumberTheory.Transcendence.Geo.Along.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzHodge

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Groups
open scoped Common.Analytic
open Disk
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {R : Type} [CommRing R] (S : SchFT R) (hs : Smooth S.π) (hp : IsProjective S.π)
    (r : R →+* ℂ) (i : ℤ)
local notation "Z" => asQP S hs hp
local notation "recov" => asSFTRecover S hs hp

theorem recover_betti (v : ((Z).B r ℂ).slice i) :
    fiberK (Z) r ℂ i (Cell.pullB (Sp.pt r) ℂ i (Cell.singleMap (recov).hom)
      (cellBetti S hs hp r ℂ i v)) = v := by
  let := fiber_metrizable S hs hp r
  let := fiber_slc S hs hp r
  let a : C(S.pt (Sp.pt r),(Z).pt r) := ⟨_,(asQPHomeo S hs hp r).symm.continuous⟩
  let b := (recov).hom.an (Sp.pt r)
  have he : a.comp (b.comp (Disk.fiberMap (Z) r)) = ContinuousMap.id _ := by
    ext1 x
    exact (congrArg a (asSFTRecover_pt S hs hp r x)).trans
      ((asQPHomeo S hs hp r).symm_apply_apply x)
  apply (Cubical.bettiLinear ((Z).pt r) ℂ i).injective
  rw [fiberK_read,Cell.singleB_pullB]
  simp only [cellBetti,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  refine (congrArg (fun z => Betti.pullH ℂ (Disk.fiberMap (Z) r) i (Betti.pullH ℂ b i z))
    (Cubical.bettiLinear_pull ℂ a i v)).trans ?_
  erw [← Betti.pullH_comp_apply,← Betti.pullH_comp_apply,he,Betti.pullH_id]
  rfl

theorem read_hodge {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I ℚ ((Cell.single S).HB (Sp.pt r) ℚ i)) {M : MHS I}
    (hm : FitsMHS (Sp.pt r) b M) (j : ℤ) (x : I → ℂ) (hx : x ∈ M.F j) :
    ((cellBetti S hs hp r ℂ i).symm (betti b x)).val ∈ ((Z).MH r).F j := by
  let a := (Cell.singleFunctor _).mapIso (recov)
  have hc := (actualFiber_cart (Z) r).rcomp a.hom
  have h := (hm (RingHom.id ℂ) _ (actualFiber_point r) hc).2 j
  rw [h,Submodule.mem_comap,LinearMap.comp_apply,Cell.Along.pullB_rcomp,
    fiberK_hodge _ ((asQP_proj S hs hp).bc r),fiberK_cart] at hx
  have eq := recover_betti S hs hp r i ((cellBetti S hs hp r ℂ i).symm (betti b x))
  rw [LinearEquiv.apply_symm_apply] at eq
  rw [← eq]
  exact hx

#print axioms read_hodge
end AbsoluteHodge.Bridge.RankTest.Tate
