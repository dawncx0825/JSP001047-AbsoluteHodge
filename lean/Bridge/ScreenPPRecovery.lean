module
public import Bridge.ScreenPPCamera
public import Bridge.ScreenPPSeam
public import Bridge.ScreenPPMixer
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.ConjugationProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UniformThresholds
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Restrict the moving frame to the chosen wide band and isolate the
active part. The decomposition retains length differences, including
after conjugation and reunion with the dormant part. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

attribute [local instance] Arena.Facts.holds FullBand.Numeric.holds StateLaws.holds StepMotion.holds
  Stove.holds Lens.holds Nesting.holds BandStepComparison.holds DigitBand.CropLaw.holds
  AmbientSpace.AmbientLaw.holds AmbientSpace.StepLaw.holds
  ThermalInput.of_prerequisites Direct.of_prerequisites
open FlagInterpolation.TransverseCharts FlagInterpolation.Station
open Matrix
open scoped Alphabet

variable {Ω I : Type} [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    [Fintype I] [DecidableEq I] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    {ξ : Splits} {w : I → ℤ} {d : Ω → I → ℝ} {H : Ω → Region} {M : ℕ}

structure BracketLaw (S : Station B t) (d : Ω → I → ℝ) (H : Ω → Region) : Prop where
  units : ∀ᶠ i in B.U, IsUnit (scaleD (d i))
  covers : (returnToLattice d (S.bottom I)).Resolved (returnToLattice d (S.top I)) H

omit [B.VanishingBatch] in
lemma bracket_law (q : Trick I S ξ) (hw : InScale M w) (hd : ComparableFrames S.K w d)
    (wid : Wide B S.N M H) : BracketLaw S d H :=
  ⟨hd.pos.mono (fun _ e => scaleD_unit e),q.retains hw hd wid⟩

namespace BracketLaw
variable (e : BracketLaw S d H) {a b : ComplexBand B t I}
include e

lemma mem (ha : a ∈ Set.Icc (S.bottom I) (S.top I)) :
    returnToLattice d a ∈ Set.Icc (returnToLattice d (S.bottom I)) (returnToLattice d (S.top I)) :=
  ⟨(wire_le_wire e.units).mpr ha.1,(wire_le_wire e.units).mpr ha.2⟩

lemma size (ha : a ∈ Set.Icc (S.bottom I) (S.top I))
    (hb : b ∈ Set.Icc (S.bottom I) (S.top I)) (h : a.length = b.length) :
    (bracket d H a).length = (bracket d H b).length := by
  have v := e.covers.sub (e.mem hb) (e.mem ha)
  unfold Resolved returnToLattice at v
  rw [length_wire e.units,length_wire e.units,h,sub_self] at v
  exact sub_eq_zero.mp v

lemma meet (ha : a ∈ Set.Icc (S.bottom I) (S.top I))
    (hb : b ∈ Set.Icc (S.bottom I) (S.top I)) :
    bracket d H (a ⊓ b) = bracket d H a ⊓ bracket d H b := by
  unfold bracket returnToLattice
  rw [wire_inf e.units]
  exact e.covers.inf (e.mem ha) (e.mem hb)

lemma join (ha : a ∈ Set.Icc (S.bottom I) (S.top I))
    (hb : b ∈ Set.Icc (S.bottom I) (S.top I)) :
    bracket d H (a ⊔ b) = bracket d H a ⊔ bracket d H b := by
  unfold bracket returnToLattice
  rw [wire_sup e.units]
  exact e.covers.sup (e.mem ha) (e.mem hb)

lemma conj (a : ComplexBand B t I) :
    bracket d H a.conj = (bracket d H a).relabel
      (fun i => (flipBand I (H i)).toEquiv) :=
  (((ConjugateFrameLaws.holds.optics I).mega H a).2 e.units).2

end BracketLaw

local notation "Flag" => Tape (UltraGerm B.U ℂ) I
local notation "Inside" => Set.Icc (S.bottom I) (S.top I)
variable {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I} {F : Ω → ℂ → Tape ℂ I}
  {z : Ω → ℂ}

lemma isolate_shot (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (range : InScale S.N p) (cam : Camera B.U F p g) (hz : OnDisk B.U z) :
    bracket d H (shot S p g z).obj ⊓ bracket d H (tip S ξ I) = plusActive S ξ d H F z := by
  have split := shot_split s range cam
  have m : (shot S p g z).obj ∈ Inside := ⟨(split.inside _ hz).lo,(split.inside _ hz).hi⟩
  have l : tip S ξ I ∈ Inside := ⟨le_inf (s.toReady.bottom_const (pole_in .plus)) q.bulb.lo,
    inf_le_right.trans q.bulb.hi⟩
  rw [← e.meet m l,tip,← inf_assoc,split.readings z hz]
  have x := s.toReady.face_on .plus ((sample_shows cam hz).fits_iff.mpr range)
  have y := s.toReady.face_on .minus ((sample_negative B.U z p g).fits_iff.mpr (scale_neg range))
  rw [s.toReady.shard.left x y]
  rfl

omit [DecidableEq I] in
lemma doubles {a x : ComplexBand B t I}
    (xa : x ∈ Set.Icc (S.bottom I) a) (ac : a.conj = a) :
    doubleUp x ∈ Set.Icc (S.bottom I) a := by
  refine ⟨xa.1.trans le_sup_left,sup_le xa.2 ?_⟩
  exact (conj_le_conj.mpr xa.2).trans_eq ac

lemma front_in (s : S.Pitched P σ) (q : Trick I S ξ) {G : Flag} (hg : Fits S.N G) :
    front S ξ G ∈ Set.Icc (S.bottom I) (S.pole I .plus) ∧
    front S ξ G ∈ Set.Icc (S.bottom I) (S.bulb I ξ.s) := by
  have g := s.toReady.face_on .plus hg
  exact ⟨⟨le_inf g.1 q.bulb.lo,inf_le_left.trans g.2⟩,
    ⟨le_inf g.1 q.bulb.lo,inf_le_right⟩⟩

lemma fronts (s : S.Pitched P σ) (q : Trick I S ξ) {G : Flag} (hg : Fits S.N G) :
    front S ξ G ∈ Inside ∧ (front S ξ G).conj ∈ Inside ∧
      doubleUp (front S ξ G) ∈ Set.Icc (S.bottom I) (S.bulb I ξ.s) := by
  have g := (front_in s q hg).2
  have v := doubles g q.conj_bulb
  exact ⟨⟨g.1,g.2.trans q.bulb.hi⟩,
    ⟨s.toReady.conj_bottom.symm.trans_le (conj_le_conj.mpr g.1),
      le_sup_right.trans (v.2.trans q.bulb.hi)⟩,v⟩

lemma hold_in (s : S.Pitched P σ) (q : Trick I S ξ) {G : Flag} (hg : Fits S.N G)
    (hd : ComparableFrames S.K w d) :
    doubleUp (hold S ξ (move d G)) ∈ Set.Icc (S.bottom I) (S.veil I ξ.s) :=
  doubles ⟨le_inf (s.toReady.face_on .plus (hg.push (matUnit hd.unit))).1 q.veil.lo,
    inf_le_right⟩ q.conj_veil

lemma join_shot (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (hd : ComparableFrames S.K w d) (range : InScale S.N p)
    (cam : Camera B.U F p g) (hz : OnDisk B.U z) {G : Flag} (hg : Fits S.N G) :
    active S ξ d H F z ⊔ dormant S ξ d H G = scenes S ξ w d H F G z := by
  have hf := (sample_shows cam hz).fits_iff.mpr range
  obtain ⟨a,b,x⟩ := fronts s q hf
  have y := hold_in s q hg hd
  have up : doubleUp (front S ξ (sample B.U F z)) ∈ Inside := ⟨x.1,x.2.trans q.bulb.hi⟩
  have down : doubleUp (hold S ξ (move d G)) ∈ Inside := ⟨y.1,y.2.trans q.veil.hi⟩
  rw [scenes,Lamp.obj,q.both (hf.push hd.unit) hg hd]
  change _ = bracket d H (doubleUp (front S ξ (push (FlagInterpolation.gauge B.U d)⁻¹
    (push (FlagInterpolation.gauge B.U d) (sample B.U F z)))) ⊔ doubleUp (hold S ξ (move d G)))
  rw [push_left hd.unit,e.join up down,doubleUp,e.join a b]
  rfl

lemma front_lengths (s : S.Pitched P σ) (q : Trick I S ξ)
    (range : InScale S.N p) (cam : Camera B.U F p g) {z' : Ω → ℂ}
    (hz : OnDisk B.U z) (hz' : OnDisk B.U z') :
    (front S ξ (sample B.U F z)).length = (front S ξ (sample B.U F z')).length ∧
    (doubleUp (front S ξ (sample B.U F z))).length =
      (doubleUp (front S ξ (sample B.U F z'))).length := by
  have a := sample_shows cam hz
  have b := sample_shows cam hz'
  have ha := a.fits_iff.mpr range
  have hb := b.fits_iff.mpr range
  have f := q.lengths ha hb (a.ht.trans b.ht.symm)
  refine ⟨f,?_⟩
  have e := s.toReady.reach_mirror (front_in s q ha).1
  have e' := s.toReady.reach_mirror (front_in s q hb).1
  unfold reachHt at e e'
  rw [f] at e
  exact sub_left_inj.mp (e.trans e'.symm)

lemma total_length (s : S.Pitched P σ) (q : Trick I S ξ) (e : BracketLaw S d H)
    (hd : ComparableFrames S.K w d) (range : InScale S.N p)
    (cam : Camera B.U F p g) {z' : Ω → ℂ}
    (hz : OnDisk B.U z) (hz' : OnDisk B.U z') {G : Flag} (hg : Fits S.N G) :
    (scenes S ξ w d H F G z).length = (scenes S ξ w d H F G z').length := by
  let x z := doubleUp (front S ξ (sample B.U F z))
  let y := doubleUp (hold S ξ (move d G))
  have hx z (h : OnDisk B.U z) : x z ∈ Set.Icc (S.bottom I) (S.bulb I ξ.s) :=
    (fronts s q ((sample_shows cam h).fits_iff.mpr range)).2.2
  have hy := hold_in s q hg hd
  have mem z (h : OnDisk B.U z) : x z ⊔ y ∈ Inside :=
    ⟨(hx z h).1.trans le_sup_left, sup_le ((hx z h).2.trans q.bulb.hi) (hy.2.trans q.veil.hi)⟩
  have eq z (h : OnDisk B.U z) : scenes S ξ w d H F G z = bracket d H (x z ⊔ y) := by
    have hf := (sample_shows cam h).fits_iff.mpr range
    rw [scenes,Lamp.obj,q.both (hf.push hd.unit) hg hd]
    unfold move
    rw [push_left hd.unit]
    rfl
  rw [eq z hz,eq z' hz']
  apply e.size (mem z hz) (mem z' hz')
  rw [q.shard.length (hx z hz) hy,q.shard.length (hx z' hz') hy]
  exact congrArg (fun r => r + y.length - (S.bottom I).length) (front_lengths s q range cam hz hz').2

end AbsoluteHodge.Bridge.PP
