module
public import Bridge.ScreenPPRungs

/-! Construct a two-sided path on the full unit interval. A diagonal choice retains the clamping and both endpoint tests. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates Filter SweepEstimates
open scoped Kinetic Compass Season Stoker Aura Topology

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {o : Oven B}
    {x y u v : Stick B} {t : Therm} {a : Activation B} {P : PairGauge}

variable [Aura] [∀ i, (B.arena i).Spry] (p : Pilot o P a)
include p

omit [∀ i, (B.arena i).Spry] in
lemma seed_gap : NearShift (o.seed a).1.obj (o.seed a).2.obj 2 := by
  apply NearShift.of_span
  rw [p.seed1_eq, p.seed2_eq]
  change (a.N Therm.unit).D (a.P _) + (a.P Therm.unit).D (a.N _) ≤ _
  rw [p.dim.D', p.dim.D, Therm.width_unit, map_one, map_ofNat]
  norm_num

def heat_ladder : Ladder {x // o.Slow x} where
  edge x y := P.LowCost o.K x.val y.val
  left x y := ⟨(o.R (x.val,y.val)).1, (p.begins.maintains x.property y.property).1⟩
  right x y := ⟨(o.R (x.val,y.val)).2, (p.begins.maintains x.property y.property).2.1⟩
  lo x r := NearShift x.val.obj (o.seed a).1.obj r
  hi y r := NearShift y.val.obj (o.seed a).2.obj r
  lo_mono h e := h.mono e
  hi_mono h e := h.mono e
  bounded₁ h := ⟨_, h.triangle (seed_gap p)⟩
  bounded₂ h := ⟨_, h.triangle (seed_gap p).symm⟩
  base ε e := by
    obtain ⟨b,c,f⟩ := p.begins.maintains p.slow₁ p.slow₂
    exact ⟨⟨_,b⟩,⟨_,c⟩,f,(fixed_shifts p).1.mono e.le,(fixed_shifts p).2.mono e.le⟩
  rung x y := (p.begins.maintains x.property y.property).2.2
  lift {x y u v} h g := column_cost p.wt p.matchesP
    (compare_steps p x.property u.property y.property v.property) h g
  contract {x y r s} h g := rung_contract p x.property y.property h g

theorem slow_path :
    ∃ z : ℤ → Stick B,
      (∀ j, Held o (z j)) ∧
      (∀ j, P.LowCost o.K (z j) (z (j+1))) ∧
      NearShift (z 0).obj (a.N Therm.unit) 0 ∧ NearShift (z 1).obj (a.P Therm.unit) 0 := by
  let Y (i : Ω) := {y : Pod (B.arena i) // Clamped (o.k i) o.C y}
  let raw (x : {x // o.Slow x}) : ∀ i, Y i := fun i => ⟨x.val i, x.property.clamped i⟩
  let price (i : Ω) (x y : Y i) := o.k i / o.r i * P.H x.val y.val
  let probe (u : Stick B) : Ladder.Probe Y := fun n i y => B.weight i * shiftedCost n y.val (u i)
  have good {x} (h : o.Slow x) := (Held.good p.wt h.clamped).shows
  obtain ⟨z,c,l,r⟩ := Ladder.diagonal (L := heat_ladder p)
    (tendsto_nat_floor_atTop.comp o.K.grows) raw price (probe (o.seed a).1) (probe (o.seed a).2)
    (fun h => h)
    (fun {x _} h => test_shift (good x.property) (good p.slow₁) h)
    (fun {x _} h => test_shift (good x.property) (good p.slow₂) h)
  let f (j : ℤ) : Stick B := fun i => (z j i).val
  have g (j) : Held o (f j) := fun i => (z j i).property
  refine ⟨f, g, c, ?_, ?_⟩
  · have q := test_limit ((g 0).good p.wt).shows (good p.slow₁) l
    rw [p.seed1_eq] at q
    exact q
  · have q := test_limit ((g 1).good p.wt).shows (good p.slow₂) r
    rw [p.seed2_eq] at q
    exact q

end AbsoluteHodge.Bridge.PP
