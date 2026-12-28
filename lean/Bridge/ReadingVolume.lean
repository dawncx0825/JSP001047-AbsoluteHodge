module
public import Bridge.ReadingUniform
public import Bridge.CuspFiberEnergy
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
/-! Use the induced Kähler metric on the actual nearby fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Matrix Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo Cell
open Kahler TopologicalSpace
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact Groups RankTest
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
  DrCmp.assembled IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {z : ℂ} (h : A.Q.C.Good x z)
local notation "G₀" => A.alongFiber x
local notation "V₀" => middleTwist A.Q.R a
local notation "P₀" => A.Q.pol.polar.choose
local notation "Y₀" => A.moving x z

attribute [local instance] moving_manifold moving_compact
open IteratedPeriods.Monodromy MumfordTate.Spec Form
local notation "J₀" => Fin A.Q.rank × Unit

open Module

section
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
    [MetrizableSpace Y] {d : ℕ}

theorem volume_inject (τ : KForm Y) (hd : PureDim Y d) (ha : 2*(a:ℤ) = (d:ℤ)) :
    Function.Injective ((cupOp ℂ Y).powMul τ.betti a (j := 0) (k := d) (by omega)) := by
  have big := (τ.hardLefschetz_betti hd).bijective (a+a) (j := 0)
    (k := 2*(d:ℤ)) (by omega) (by omega)
  intro u v h
  apply big.1
  rw [CupOp.powMul_add _ _ a a _ (show (a:ℤ)*2+0=(d:ℤ) by omega),
    CupOp.powMul_add _ _ a a _ (show (a:ℤ)*2+0=(d:ℤ) by omega), h]
end

theorem volume_bound (ha : 2*(a:ℤ) = (M.d:ℤ)) (τ : KForm (Y₀)) :
    finrank ℂ (τ.harm 0) ≤ A.Q.rank := by
  let e := readEquiv A.Q.m (A.penOver x z)
  let q := (cupOp ℂ (Y₀)).powMul τ.betti a (j := 0) (k := M.d) (by omega)
  let g := (e.symm.toLinearMap.comp q).comp (τ.bettiIso 0).toLinearMap
  have h : Function.Injective g := e.symm.injective.comp
    ((volume_inject τ (A.moving_dimension x z) ha).comp (τ.bettiIso 0).injective)
  simpa using g.finrank_le_finrank_of_injective h

#print axioms volume_bound
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
