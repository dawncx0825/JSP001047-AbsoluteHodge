module
public import Bridge.ReadingBasis
public import Bridge.ReadingLength
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import Bridge.PathOrigin
public import Bridge.DyadicFinal
/-! The complex coefficient map and the actual specialization matrix. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Set Topology Matrix Module
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo Cell
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
section
variable {W : Hall} {Y : SchFT W.A} {i : ℤ} {J : Type} [Fintype J] [DecidableEq J]
    (m : Marking W J (single Y) i) (x : W.Mark)

open Reading MumfordTate
attribute [local instance] ArtinKit.assembled
open Kahler Form TopologicalSpace RankTest IteratedPeriods.Monodromy MumfordTate.Spec
attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof
attribute [local instance] DrCmp.assembled Geo.Mixed.assembled SmoothResolution.assembled
    FilteredComparison.assembled

local notation "Y₀" => Y.pt (W.seat (W.loc x))
variable [Smooth Y.π] [IsProjective Y.π] [CompactSpace (Y.pt (W.seat (W.loc x)))]
    (τ : KForm (Y.pt (W.seat (W.loc x)))) (R : HodgeSystem 2 W J) (hr : m.DefinesRail R)
    (a : ℕ)

include hr in
theorem read_filtered (p : ℤ) (u : τ.harm i) (hu : u.val.IsFil p) :
    (readEquiv m x).symm (τ.bettiIso i u) ∈ ((middleTwist R a).fiber x).F (p-a) := by
  let q := (W.loc x).toRingHom
  let g := Sp.map q
  let c := Y.cart g
  let h := afterPt q
  let f := c.an h
  let D := Y.baseChange g
  have ds : Smooth D.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have dp : IsProjective D.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) c.pb inferInstance
  have : CompactSpace (D.pt (Sp.pt (RingHom.id ℂ))) := D.π.compactSpace_an _
  have fh : ∀ y, HolAt f y := c.pb.regAt_anHomeomorph h
  let sh := fun y => (fh y).smoothAt
  let v := (readEquiv m x).symm (τ.bettiIso i u)
  change v ∈ ((R.fiber x).tens (MHS.step Unit (-(a:ℤ)))).F (p-a)
  rw [tensor_tate_iff,show (a:ℤ)+(p-a) = p by omega]
  have hf := (hr.mhs x (RingHom.id ℂ) (Along.singleCart c) h (Along.isCart_singleCart c)).2 p
  rw [hf]
  have e : readComplex m x v = τ.bettiIso i u := (readEquiv m x).apply_symm_apply _
  have cl : d (pullGlobal f sh u.val) = 0 := by
    exact (Form.d_pull u.val).trans (by rw [τ.harm_closed u,map_zero])
  apply Cell.mem_F_of_integralClass (pull_global_fil (f := f) fh hu) cl
  erw [LinearMap.comp_apply,Along.singleB_pullB_cart]
  change (restrictSmooth ℂ _).H i (pullH ℂ f i (readComplex m x v)) = _
  erw [e,τ.bettiIso_apply,← drIso_pull f sh]
  erw [pullCx_cls _ _ _ _ (τ.harm_closed u)]
  exact restrictSmooth_drIso_cls i cl

include hr in
theorem read_metric (ha : 2*(a:ℤ) = i)
    {Q : Pairing (J × Unit)} (pol : Antipodal Q 0 ((middleTwist R a).fiber x).F) :
    FiberMetric τ Q ((middleTwist R a).fiber x).F a i (readEquiv m x) :=
  ⟨ha,pol,read_star m x,read_filtered m x τ R hr a⟩

#print axioms read_metric
end
end AbsoluteHodge.Bridge.Affine.Pencil
