module

public import Bridge.CuspSmoothFiltered

/-! Extract an actual filtered closed form and an actual filtered
boundary primitive representing the original class on smooth simplices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 3600000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H

section
variable {X D : PlotCat.{0} .hol} (f : D ⟶ X) (p : ℤ)
local notation "u" => f.toContinuousMap
local notation "du" => (fun a => RegAt.smoothAt (f.regAt a))

def fiberLift :
    Cx.fiber ((filteredDiagram p).cx.globalCx.map f.op) ⟶ₖ Form.relCx u du :=
  Cx.fiber.map _ _ ((smoothLift p).naturality f.op)

theorem liftForms {i : ℤ}
    (x : (Cx.fiber ((filteredDiagram p).cx.globalCx.map f.op)).H i) :
    ∃ (α : Form X) (β : Form D),
      α.HasDeg i ∧ β.HasDeg (i-1) ∧ α.IsFil p ∧ β.IsFil p ∧
      Form.d α = 0 ∧ Form.pullGlobal u du α = Form.d β ∧
      (Form.relIntegration u du).H i ((fiberLift f p).H i x) =
        Form.relIntegralClass u du i α β := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  let y := (fiberLift f p).f i z
  have hy : (Form.relCx u du).Cycle y := hz.map _
  obtain ⟨ha,hb⟩ := (Cx.fiber.cycle_iff y).mp hy
  let a := Cx.fiber.fst y
  let b := Cx.fiber.snd y
  have da : Form.d (Form.val a) = 0 := (Form.cycle_iff a).mp ha
  have db : Form.pullGlobal u du (Form.val a) = Form.d (Form.val b) :=
    congrArg (Form.val (X := D) (U := ⊤) (i := i)) hb
  refine ⟨Form.val a, Form.val b, Form.hasDeg_val _, Form.hasDeg_val _,
    smoothLift_filtered p X i (Cx.fiber.fst z),
    smoothLift_filtered p D (i-1) (Cx.fiber.snd z), da, db, ?_⟩
  have e : Form.relTerm u du i (Form.val a) (Form.val b) = y := by
    rw [Form.relTerm, Form.term_val, Form.term_val]
    rfl
  rw [Cx.Hom.H_cl _ hz, ← Form.relIntegration_cls i da db, Form.relCls, e]

end

variable {K : Type} [Field K] {s : K →+* ℂ} {i p : ℤ}
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)

theorem pair_filtered_forms [Geo.HodgeComparison] {X D : SchFT K}
    [Smooth X.π] [Smooth D.π] [IsProjective X.π] [IsProjective D.π]
    (f : D ⟶ X) {x : (pair f).HB (Sp.pt s) ℂ i} (hx : x ∈ (pair f).F s i p) :
    ∃ (α : Form (X.pt (Sp.pt s))) (β : Form (D.pt (Sp.pt s))),
      α.HasDeg i ∧ β.HasDeg (i-1) ∧ α.IsFil p ∧ β.IsFil p ∧
      Form.d α = 0 ∧ Form.pullGlobal (f.an (Sp.pt s)) (smoothAtAn _ f) α = Form.d β ∧
      (relRestrictSmooth ℂ (f.an (Sp.pt s)) (smoothAtAn _ f)).H i
        (pairB (Sp.pt s) ℂ i f x) =
      Form.relIntegralClass (f.an (Sp.pt s)) (smoothAtAn _ f) i α β := by
  obtain ⟨w,hw⟩ := pair_smooth_filtered f hx
  have e := congrArg ((cohPairIso (smoothVia AF ℂ) f).hom.H i) hw
  erw [Cx.square_H_apply (cohPairIso_nat _ _ _),
    Cx.square_H_apply (cohPairIso_nat _ _ _),
    Cx.square_H_apply (cohPairIso_nat _ _ _)] at e
  obtain ⟨α,β,ha,hb,fa,fb,da,db,t⟩ := liftForms ((AF).map f) p
    ((cohPairIso ((AF).op ⋙ (filteredDiagram p).cx.globalCx) f).hom.H i w)
  exact ⟨α,β,ha,hb,fa,fb,da,db,e.trans t⟩

#print axioms liftForms
#print axioms pair_filtered_forms
end AbsoluteHodge.Bridge.Disk.Shore.Compact
