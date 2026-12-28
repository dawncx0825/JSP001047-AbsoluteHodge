module
public import Bridge.OpenComplex
public import Bridge.OpenNormalize
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof

/-! A primitive of the difference of two representatives whose
restriction to every boundary component vanishes. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 2100000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
variable {K : Type} [Field K] {ι : Type} [LinearOrder ι] [Fintype ι]
    {X : Cube ι ⥤ SchFT K} {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) {s : K →+* ℂ} {n p : ℤ}
set_option quotPrecheck false
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)
local notation "Q" => formsVia AF
local notation "P" => (AF).op ⋙ (filteredDiagram p).cx.globalCx
local notation "L" => (smoothLift p).whisker (AF).op
local notation "A" => Cube.cell X
local notation "Z" => (X.obj Cube.empty).pt (Sp.pt s)

include h hs
theorem integration_on_cube : ((A).cohNat (viaIntegration AF)).Qiso := by
  let := SmoothResolution.assemblyStep
  apply (A).qiso_cohNat
  intro a
  have sm := h.smooth hs a
  obtain ⟨_,_⟩ := drGood_an s (Y := X.obj a)
  exact Form.integration_qiso (X := (AF).obj (X.obj a))

include hp
theorem primitive {x : T X (Q) n} (a : Ambient x) (hx : ((A).coh (Q)).Cycle x)
    {α : Form (Z)} (ha : α.HasDeg n) (origin : x.val Cube.empty n = Form.term n α)
    {w : ((A).coh (P)).H n}
    (e : ((A).cohNat (viaIntegration AF)).H n (((A).coh (Q)).cl x) =
       ((A).cohNat (viaIntegration AF)).H n (((A).cohNat (L)).H n w)) :
    ∃ γ : Form (Z), γ.HasDeg (n-1) ∧ (α + Form.d γ).IsFil p ∧
      ∀ i, along X (Sp.pt s) Cube.empty i γ = 0 := by
  have g := ((integration_on_cube h hs (s := s)) n).injective e
  obtain ⟨z,y,az,ay,dy⟩ := normalize_pair (lift_filtered h hs hp s p)
    (lift_ordinary h hs hp s) (L) a hx g
  have yd := congrArg (fun v : T X (Q) n => v.val Cube.empty n) dy
  change (((A).coh (Q)).d (sub_add_cancel n 1) y).val Cube.empty n = _ at yd
  rw [at_origin,Cell.val_sub,Cell.val_cohNat,origin] at yd
  let γ : Form (Z) := Form.val (y.val Cube.empty (n-1))
  let β : Form (Z) := Form.val (((smoothLift p).app (op ((AF).obj (X.obj Cube.empty)))).f n
      (z.val Cube.empty n))
  have eq : Form.d γ = β - α := by
    have u := congrArg (Form.val (X := Z) (U := ⊤) (i := n)) yd
    erw [map_sub,ha.val_term] at u
    exact u
  refine ⟨γ,Form.hasDeg_val _,?_,?_⟩
  · rw [eq,add_comm,sub_add_cancel]
    exact smoothLift_filtered p _ n _
  · intro i
    have q : Ambient (((A).coh (Q)).d (sub_add_cancel n 1) y) := by
      rw [dy]
      exact (az.map _).sub a
    unfold γ
    erw [← read_res,restrict_zero ay q i,map_zero]

#print axioms primitive
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
