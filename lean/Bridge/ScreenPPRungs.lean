module
public import Bridge.ScreenPPTrim
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservation

/-! Use the slow class to extend finite paths by one step with a contracting endpoint error. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates Filter SweepEstimates
open scoped Kinetic Compass Season Stoker Aura Topology

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {o : Oven B}
    {x y u v : Stick B} {t : Therm} {a : Activation B} {P : PairGauge}

lemma Held.nest (tr : B.Trace o.K) (hx : Held o x) : Nest B.U o.k x := by
  obtain ⟨b,hb⟩ := clamp_close o.C
  refine ⟨b, .of_forall fun i => ⟨(hx i).maxwell, ?_⟩⟩
  obtain ⟨z,_,e⟩ := hx i
  rw [← e]
  exact hb (tr.one_lt i).le z

lemma Held.sweep [Kinetic] (tr : B.Trace o.K) (hx : Held o x) (hy : Held o y)
    (h : P.LowCost o.K x y) : Sweepable P B.U o.k x y :=
  ⟨hx.nest tr, hy.nest tr, .of_forall fun i => ((hx i).edge (hy i) (tr.one_lt i).le).2.2, h⟩

variable [Aura] [∀ i, (B.arena i).Spry] (p : Pilot o P a)
include p

lemma compare_steps (hx : o.Slow x) (hy : o.Slow y) (hu : o.Slow u) (hv : o.Slow v) :
    ColumnTrial P o.K x y u v (o.R (x,y)).1 (o.R (x,y)).2 (o.R (u,v)).1 (o.R (u,v)).2 :=
  fun i => ((heatingBound_holds.warmth p.matchesP (p.high i) o.C).compares
    (x := (x i, y i)) (y := (u i, v i))
    ⟨hx.clamped i,hy.clamped i⟩ ⟨hu.clamped i,hv.clamped i⟩).2

lemma shifted_step (hx : o.Slow x) (hy : o.Slow y) (hu : o.Slow u) (hv : o.Slow v)
    {s : ℝ} (hs : 0 < s) :
    (o.R (x,y)).1.obj.Dshift s (o.R (u,v)).1.obj +
      (o.R (x,y)).2.obj.Dshift s (o.R (u,v)).2.obj ≤ x.obj.Dshift s u.obj + y.obj.Dshift s v.obj := by
  obtain ⟨b,c,_⟩ := p.begins.maintains hx hy
  obtain ⟨d,e,_⟩ := p.begins.maintains hu hv
  have good {w} (h : o.Slow w) := Held.good p.wt h.clamped
  exact column_defect p.wt (good hx) (good hy) (good hu) (good hv)
    (good b) (good c) (good d) (good e) (compare_steps p hx hy hu hv) hs.le

lemma rung_sweep (hx : o.Slow x) (hy : o.Slow y) :
    Sweepable P B.U o.k (o.R (x,y)).1 (o.R (x,y)).2 := by
  obtain ⟨u,v,h⟩ := p.begins.maintains hx hy
  exact Held.sweep p.wt u.clamped v.clamped h

lemma fixed_shifts :
    NearShift (o.R (o.seed a)).1.obj (o.seed a).1.obj 0 ∧
    NearShift (o.R (o.seed a)).2.obj (o.seed a).2.obj 0 := by
  obtain ⟨b,c,_⟩ := p.begins.maintains p.slow₁ p.slow₂
  have good {w} (h : o.Slow w) := Held.good p.wt h.clamped
  exact ⟨.of_sq ((p.together (good b) (good p.slow₁)).mp p.begins.stable.1),
    .of_sq ((p.together (good c) (good p.slow₂)).mp p.begins.stable.2)⟩

lemma rung_contract (hx : o.Slow x) (hy : o.Slow y) {r s : ℝ}
    (h : NearShift x.obj (o.seed a).1.obj r) (g : NearShift y.obj (o.seed a).2.obj s) :
    NearShift (o.R (x,y)).1.obj (o.seed a).1.obj ((r+s)/2) ∧
    NearShift (o.R (x,y)).2.obj (o.seed a).2.obj ((r+s)/2) := by
  have f := rung_sweep p hx hy
  have m := rung_sweep p p.slow₁ p.slow₂
  have k := Soil.of_trace p.wt
  obtain ⟨l,w⟩ := near_lift (u' := (o.R (o.seed a)).1.obj) (v' := (o.R (o.seed a)).2.obj)
    (x' := (o.R (x,y)).1.obj) (y' := (o.R (x,y)).2.obj) h g
    (fun _ e => ⟨shifted_step p hx hy p.slow₁ p.slow₂ e, shifted_step p p.slow₁ p.slow₂ hx hy e⟩)
    (fun _ e => ⟨f.Dshift p.matchesP k m e.le, m.Dshift p.matchesP k f e.le⟩)
  have hh := l.triangle (fixed_shifts p).1
  have gg := w.triangle (fixed_shifts p).2
  rw [add_zero] at hh gg
  exact ⟨hh,gg⟩

end AbsoluteHodge.Bridge.PP
