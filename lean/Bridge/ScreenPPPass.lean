module
public import Bridge.ScreenPPCarry

/-! Passing a fractional query is monotone in the macroscopic order. The shear displacement is controlled by the order defect. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand Arena
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {I : Type} [Fintype I]
    {a b : FullBand B t I} {x y : Raw B.deep (FullLabels I)} {q : Query I}
    {m : ∀ i, Meter (B.arena i)}

abbrev depthK (K : LogScale B.U) (i : Ω × ℕ) := K.height i.1

abbrev scan (K : LogScale B.U) (m : ∀ i, Meter (B.arena i))
    (t : Therm) (x : Raw B.deep (FullLabels I)) (q : Query I) :=
  Pass B.deep.U (depthK (B:=B) K) id (fun i => m i.1) t.u x (fun _ => ask q)

omit [B.VanishingBatch] in
lemma scan_radial {f : BandFamily B t I}
    (h : radialPass B.U K.height m t (fun i => (f i).rho) (fun _ _ => q)) :
    scan K m t f.full q := by
  intro Q _ w sw bd
  exact (h Q w sw bd).mono_left (fun _ hs => Inner.via_limit B.U default hs)

lemma depth_season (s : AsymptoticMeasurements B.U K.height m) :
    Season B.deep.U (depthK (B:=B) K) (fun i => m i.1) :=
  s.season.pull ((default : LimitStates.Inner Ω).rk B.U).tendsto

lemma pulse (tr : B.Trace K) (le : a ≤ b)
    (hx : x.Shows a.full) (hy : y.Shows b.full)
    (cx : x.Caps t.l t.u) (cy : y.Caps t.l t.u) :
    Faint B.deep.U (depthK (B:=B) K) (fun i => displacement id (y i) (x i)) := by
  let F i := displacement id (y i) (x i) ^ 2
  have z : B.deep.eval F = 0 := by
    apply le_antisymm
    · have e : B.deep.eval (fun i => 2 * (t.u-t.l) * Arena.D (x i) (y i)) = 0 := by
        rw [Scale.eval_const_mul]
        change _ * x.D y = _
        rw [hx.D_eq hy, full_D, FullBand.le_iff.mp le, map_zero, mul_zero]
      refine (B.deep.eval_mono ?_).trans_eq e
      filter_upwards [cx,cy] with i h g
      exact displacement_sq_le id g.lower h.upper t.le
    · exact B.deep.eval_nonneg (.of_forall fun _ => sq_nonneg _)
  refine faint_of_sq (.of_forall fun _ => dist_nonneg) ?_
  apply (B.deep.eval_eq_zero_iff.mp z).congr
  intro i
  change B.weight i.1 * F i = F i / _
  rw [tr.weight, div_eq_mul_inv, mul_comm]

lemma scan_up (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m) (le : a ≤ b)
    (hx : x.Shows a.full) (hy : y.Shows b.full)
    (cx : x.Caps t.l t.u) (cy : y.Caps t.l t.u) (h : scan K m t x q) :
    scan K m t y q := by
  rintro Q _ w hw ⟨d,bd⟩
  have gg := (depth_season s).grows
  have g := pulse tr le hx hy cx cy
  let C := 4 * (‖q‖ * 3 * |d|) + 2 * (t.u-t.l) * √(width (I → CarryDigit))
  apply faint_of_bound (faint_add (faint_add (faint_mul 2 (h Q w hw ⟨d,bd⟩)) (faint_mul 2 g))
    (faint_const gg C))
  obtain ⟨toll,hm⟩ := s.laws
  filter_upwards [cx,cy] with i hx' hy'
  exact ⟨(hm _).nonneg .., carry_price q (hm _) t (Straddles.radial' (Nat.zero_le _))
    hy'.lower hx'.lower (hw i) (abs_nonneg d) (fun j => (bd i j).trans (le_abs_self d))⟩

end AbsoluteHodge.Bridge.PP
