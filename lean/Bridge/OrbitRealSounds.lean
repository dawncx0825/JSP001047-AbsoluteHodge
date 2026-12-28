module
public import Bridge.OrbitRealGate

/-! A single choice of guarded notes works at every embedding of a
marked orbit branch. No height cutoff or shrinking is needed here. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds PeriodBounds.SchwarzBounds
variable [Digit] {W : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {C : Cage W} {V : HodgeSystem Digit.val C.W I}
    (h : V.IntegralVariation 0) (g : C.Generates V) (hc : C.cusp) (hl : C.large)
    (fr : ArithmeticSystem.TorsorFrame h.integral)

local notation "D" => realBlock h g hc hl fr

def homeNotes (x : W.Mark) : (D).Notes := fun n r i =>
  (frameGauge (fr.T n) (fr.frame n (C.gate.lift x)) (qbar.val.toRingHom.comp r))⁻¹.val *ᵥ
    (fun j => (i.val j : DigitRing n))

theorem notes_match {Z : Type} (b : MarkedOrbitBranch W Z) {i : Z} (p : Pick b.leaf i) :
    (D).MatchesFrame (homeNotes h g hc hl fr b.x) b.coord p.σ (b.plays p)
      (realFrames h g hc hl fr) := by
  intro n r _ a y hb hy he j
  let t := (markedLines C).base y
  let σ := p.aut.toRingHom
  have hc' (z : W.A) : σ (W.loc b.x z) = W.loc t z :=
    (b.plays_spec p z).trans (DFunLike.congr_fun (congrArg W.loc hb.symm) z)
  have e (z : C.W.A) : σ (C.W.loc (C.gate.lift b.x) z) = C.W.loc (C.gate.lift t) z := by
    rw [C.gate.loc_lift,C.gate.loc_lift]
    exact hc' _
  let v : {v | (V.pull C.gate).Guards v} := j
  have hv := v.property.invariant b.x t (W.via σ hc')
  change (V.tr (C.gate.lift b.x) (C.gate.lift t)
    (C.gate.sendLift b.x t (W.via σ hc'))).val *ᵥ _ = _ at hv
  rw [Pass.sendLift,Hom.send_via] at hv
  have ht := frame_coord fr h.bettiIntegral n (C.gate.lift b.x) (C.gate.lift t) (above C y)
    (aux_loc C hy) σ e v.val hv (qbar.val.toRingHom.comp r) a he
  change _ = fun k => (noteAt C h.bettiIntegral {v | (V.pull C.gate).Guards v} v y k : DigitRing n)
  rw [noteAt_eq C h.bettiIntegral _ v hy]
  exact ht

end AbsoluteHodge.Bridge.Disk
