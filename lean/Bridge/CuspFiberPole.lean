module
public import Bridge.CuspProjectiveCurvature
public import Bridge.CuspTubeUniversal

/-! The hyperplane supplied by the actual affine compactification
gives the defining function needed by the analytic estimates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore
set_option maxHeartbeats 2400000
variable {A : Type} [CommRing A] (F : Fiber A) [CManifold (F.X.pt F.s)]

theorem pole_exists :
    ∃ P : LogPole (F.X.pt F.s), ∀ x, P.r x = 0 ↔ x ∈ F.bdry := by
  obtain ⟨ι,hi,e,j,_,he⟩ := F.M.hyperplane
  letI := Fintype.ofFinite ι
  let f : F.X.pt F.s → CP ι := fun x => e.pt x.val
  have hf : ∀ x, HolAt f x := fun x => (e.regAt_pt _).comp regAt_subtype_val
  refine ⟨(Hyperplane.pole j).pull f hf,fun x => ?_⟩
  change Hyperplane.weight j (e.pt x.val) = 0 ↔ x.val.support ∉ F.U
  rw [← not_ne_iff,Hyperplane.weight_iff,PSpace.inChart_iff,Scheme.pt.support_pt,he]
  rfl

theorem down_hol (x) : HolAt (F.down.an F.s) x :=
  ((SFT.anPlotFunctor F.s).map F.down).regAt x

variable [CManifold (F.total.pt F.s)]

def pole_total (P : LogPole (F.X.pt F.s)) : LogPole (F.total.pt F.s) :=
  P.pull (F.down.an F.s) F.down_hol

theorem spread_wedge (M : F.Mask) (a b : Form (F.X.pt F.s)) :
    F.spread M.θ (a * b) =
      pullGlobal (F.down.an F.s) (smoothAtAn F.s F.down) a * F.spread M.θ b := by
  rw [spread,spread,map_mul,← mul_assoc,← mul_assoc,M.dt.comm_zero]

#print axioms pole_exists
#print axioms spread_wedge
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
