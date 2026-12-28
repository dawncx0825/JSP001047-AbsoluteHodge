module
public import Bridge.ScreenPPColumns
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.EllipticPair

/-! Pass from clamped sticks to bands strictly inside the unit interval. Preserve both endpoint identities and the uniform bounds. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open LimitStates Filter SweepEstimates
open scoped Kinetic Topology

attribute [local instance] FullBandLaws.holds

structure Inside (t : Therm) : Prop where
  lo : 0 < t.l
  width : 0 < t.width
  hi : t.u < 1

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {o : Oven B}
    {x y : Stick B} {t : Therm} {a : Activation B}

def Held (o : Oven B) (x : Stick B) : Prop := ∀ i, Clamped (o.k i) o.C (x i)

lemma Held.good (tr : B.Trace o.K) (h : Held o x) : x.Good :=
  ⟨.of_forall fun i => (h i).localized (tr.one_lt i).le, .of_forall fun i => (h i).maxwell⟩

namespace Inside

variable (u : Inside t)

def low : Therm.unit.Span := ⟨t.l, u.lo.le, (t.le.trans u.hi.le)⟩

def high : (Therm.unit.top u.low).Span := ⟨t.u, t.le, u.hi.le⟩

def trim (x : Stick B) : ComplexBandFamily B t Unit :=
  (x.sliceHigh u.low).sliceLow u.high

lemma trim_eq (u : Inside t) {m : ∀ t, ComplexBand B t Unit}
    (s : Activation.Slices m) (hx : x.Good)
    (pure : (m Therm.unit).Pure) (h : NearShift x.obj (m Therm.unit) 0) :
    (u.trim x).obj = m t := by
  have hl : 0 < (Therm.unit.top u.low).width :=
    sub_pos.mpr (show t.l < 1 from t.le.trans_lt u.hi)
  have e : ((m Therm.unit).sliceHigh u.low).sliceLow u.high = m t := by
    rw [s.high _ _ hl]
    exact s.low _ _ u.width
  have hh : (u.trim x).Shows ((x.obj.sliceHigh u.low).sliceLow u.high) :=
    (hx.shows.sliceHigh _).sliceLow _
  rw [hh.eq, ← e]
  apply FullBand.fullIn_injective default
  dsimp only
  rw [FullBand.fullIn_default, FullBand.fullIn_default,
    FullBand.full_sliceLow, FullBand.full_sliceLow, FullBand.full_sliceHigh,
    FullBand.full_sliceHigh]
  exact (h.symm.clip pure u.lo u.hi t.le).symm

lemma trim_close (u : Inside t) (o : Oven B) (tr : B.Trace o.K) :
    ∃ b : Bond, ∀ (x : Stick B), Held o x → ∀ i, (u.trim x i).Close b (o.k i) := by
  obtain ⟨b,hb⟩ := clamp_close o.C
  obtain ⟨d,hd⟩ := StateSpace.slice_rate (ι := Unit × Bool) Therm.unit.width b
  obtain ⟨f,hf⟩ := StateSpace.slice_rate (ι := Unit × Bool) (Therm.unit.top u.low).width d
  refine ⟨f, ?_⟩
  intro x hx i
  have g : (x i).Close b (o.k i) := by
    obtain ⟨y,_,e⟩ := hx i
    rw [← e]
    exact hb (tr.one_lt i).le y
  exact (hf le_rfl u.high (hd le_rfl u.low g).2.1).1

lemma trim_maxwell (u : Inside t) (h : Held o x) (i : Ω) :
    (u.trim x i).Maxwell :=
  StateSpace.Maxwell.sliceLow (StateSpace.Maxwell.sliceHigh (h i).maxwell u.low) u.high

lemma trim_shear [Kinetic] (u : Inside t) (tr : B.Trace o.K)
    (hx : Held o x) (hy : Held o y) (i : Ω) :
    ShearBound (u.trim x i) (u.trim y i) (Real.exp (load o.C * o.k i)) := by
  have e := (hx i).shear (hy i) (tr.one_lt i).le
  exact (Vec.MoreSpeed.atA.shear_slice (Vec.MoreSpeed.atA.shear_slice e u.low).2 u.high).1

end Inside

end AbsoluteHodge.Bridge.PP
