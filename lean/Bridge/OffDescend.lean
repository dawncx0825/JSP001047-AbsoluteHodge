module
public import Bridge.ReadingDescent
public import Bridge.OpenLift
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

/-! Pullback by the inverse Cartesian comparison preserves all of the
zero restrictions on the boundary components. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods Geo Form
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore.Compact
set_option maxHeartbeats 1800000
namespace Reading
open SFT
variable {S T : Scheme.{0}} {u : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    {D X : SFT S} {D' X' : SFT T}
    {b : D ⟶ X} {b' : D' ⟶ X'}
    {cd : Cart u D' D} {cx : Cart u X' X}
    (hc : cd.Comm cx b' b) (e : u.pt t = s)

include hc in
theorem return_comm : (returnMap cx e).comp (b.an s) = (b'.an t).comp (returnMap cd e) := by
  apply ContinuousMap.ext
  intro z
  apply (cx.ptHomeo e).injective
  have a : cx.an e (returnMap cx e (b.an s z)) = b.an s z :=
    DFunLike.congr_fun (return_right cx e) _
  have q : cd.an e (returnMap cd e z) = z := DFunLike.congr_fun (return_right cd e) _
  have v : cx.an e (b'.an t (returnMap cd e z)) =
      b.an s (cd.an e (returnMap cd e z)) := DFunLike.congr_fun (hc.an e) _
  change cx.an e (returnMap cx e (b.an s z)) = cx.an e (b'.an t (returnMap cd e z))
  rw [a,v,q]

include hc in
theorem return_zero (γ : Form (X'.pt t))
    (van : pullGlobal (b'.an t) (smoothAtAn t b') γ = 0) :
    pullGlobal (b.an s) (smoothAtAn s b)
      (pullGlobal (returnMap cx e) (fun z => (return_hol cx e z).smoothAt) γ) = 0 := by
  have r (z) : SmoothAt (returnMap cd e) z := (return_hol cd e z).smoothAt
  have sm (z) : SmoothAt ((b'.an t).comp (returnMap cd e)) z :=
    (smoothAtAn t b' _).comp (r z)
  rw [pull_global_comp _ _ sm (return_comm hc e),← pull_global_comp r (smoothAtAn t b') sm rfl,
    van,map_zero]

#print axioms return_zero
end Reading

namespace Pencil
open Reading
variable {W : Hall} (M : AffineCompactification W.A) (y : W.Mark)
set_option quotPrecheck false
local notation "q₀" => (W.loc y).toRingHom
local notation "t₀" => Sp.pt (RingHom.id ℂ)

open Groups Betti Cell
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
theorem descend_along
    (γ : Form ((M.bar.baseChange (Sp.map q₀)).pt t₀))
    (van : ∀ i, Axis.along (M.baseChange q₀).cube t₀ Cube.empty i γ = 0) :
    ∀ i, Axis.along M.cube (overMark M y).s Cube.empty i (descend M y γ) = 0 := by
  intro i
  have h := (M.cubeCart q₀).comm (Axis.step Cube.empty i)
  rw [M.cubeCart_empty] at h
  exact return_zero h (afterPt q₀) γ (van i)

#print axioms descend_along
end Pencil
end AbsoluteHodge.Bridge.Affine
