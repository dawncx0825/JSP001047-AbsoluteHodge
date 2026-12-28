module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AbsoluteGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.StepProfile
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Box

/-! Recover a step profile by cutting at the transition digit. Move the step across a resolved interval of full gain. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

variable [Lens]
open scoped Alphabet

variable [Digit] {Ω I : Type} [Finite I] {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {a b : FullBand B t I}
    {K : LogScale B.U} {J : Ω → Region} {l u θ : ℝ}

lemma gain_low : a.gain J ≤ 0 → a.onBand J = Obj.anchor _ _ t.l := by
  intro h
  symm
  exact Obj.eq_of_length_le (a.band_onBand J).lower (sub_nonpos.mp h)

lemma gain_high (box : B.Box J l u) :
    a.onBand J = Obj.anchor _ _ t.u ↔
    a.gain J = algebraMap ℝ _ (Nat.card I * t.width * (u - l)) := by
  rw [gain_eq, B.mass_all, box.coordHi, box.coordLo]
  constructor
  · intro h
    rw [h, Obj.length_anchor, B.mass_all, box.coordHi, box.coordLo]
    simp only [Therm.width, map_mul, map_natCast, map_sub]
    ring
  · intro h
    refine Obj.eq_of_length_le (a.band_onBand J).upper (le_of_eq ?_)
    rw [Obj.length_anchor, B.mass_all, box.coordHi, box.coordLo]
    simp only [Therm.width, map_mul, map_natCast, map_sub] at h ⊢
    linear_combination -h

lemma sides_profile [Nesting] (tr : B.Trace K) : a.Profile θ ↔ a.Sides θ := by
  constructor
  · intro h J l u box
    have d : a.gain J = algebraMap ℝ _ (Nat.card I * t.width * (u - max l (min u θ))) :=
      (h box).2
    constructor
    · intro hu
      apply gain_low
      rw [d, min_eq_left hu, max_eq_right box.le, sub_self, mul_zero, map_zero]
    · intro hl
      rw [gain_high box, d, max_eq_left (min_le_of_right_le hl)]
  intro h J l u box
  change _ ∧ a.gain J = _
  by_cases hu : u ≤ θ
  · have hh := (h box).1 hu
    rw [hh, min_eq_left hu, max_eq_right box.le, sub_self, mul_zero, map_zero]
    refine ⟨Obj.pureOn_cold t.le, ?_⟩
    change (a.onBand J).length - _ = 0
    rw [hh, sub_self]
  by_cases hl : θ ≤ l
  · have hh := (h box).2 hl
    rw [hh, max_eq_left (min_le_of_right_le hl)]
    exact ⟨Obj.pureOn_hot t.le, (gain_high box).mp hh⟩
  let c := Digit.place K θ
  have hr : max l (min u θ) = θ := by
    rw [min_eq_right (not_le.mp hu).le, max_eq_right (not_le.mp hl).le]
  have bl := box.low (tr.place_at θ)
  have br := box.high (tr.place_at θ)
  rw [hr] at bl br
  have hq := (h bl).1 le_rfl
  have hk := (h br).2 le_rfl
  constructor
  · have ee := a.cut_restrict (fun i => (J i).all I) (fun i _ => c i)
    refine Obj.PureOn.of_grade (fun i => (((J i).all I).cut fun _ => c i).good)
      (a.band_onBand J) ?_ ?_
    · rw [show (a.onBand J).gradeQ _ = _ from ee.1]
      change (a.onBand (fun i => (J i).low (Digit.place K θ i))).PureOn t.l t.u
      exact hq.symm ▸ Obj.pureOn_cold t.le
    · rw [show (a.onBand J).gradeK _ = _ from ee.2]
      change (a.onBand (fun i => (J i).high (Digit.place K θ i))).PureOn t.l t.u
      exact hk.symm ▸ Obj.pureOn_hot t.le
  · have z : a.gain (fun i => (J i).low (c i)) = 0 := sub_eq_zero.mpr (congrArg _ hq)
    rw [gain_chop a J c, z, zero_add, hr]
    exact (gain_high br).mp hk

omit [B.VanishingBatch] in
lemma profile_gain (h : a.Profile θ) (box : B.Box J l u) :
    a.gain J = algebraMap ℝ _ (Nat.card I * t.width * (u - max l (min u θ))) :=
  (h box).2

lemma next_profile [Nesting] (tr : B.Trace K)
    (aa : a.Profile 0) (ab : a ≤ b) (d : b.length - a.length =
      algebraMap ℝ _ (Nat.card I * t.width))
    (box : B.Box J (-1) 0) (r : a.Resolved b J) : b.Profile (-1) := by
  apply (sides_profile tr).mpr
  intro H l u bh
  let Z := fun i => J i ⊔ H i
  have bz : B.Box Z (min (-1) l) (max 0 u) := box.sup bh
  have dz := resolved_gain.mp (r.enlarge ab (V := Z) (.of_forall fun _ => le_sup_left))
  rw [d, profile_gain aa bz, min_eq_right (le_max_left _ _),
    max_eq_right ((min_le_left _ _).trans (by norm_num : (-1 : ℝ) ≤ 0)), sub_zero] at dz
  constructor
  · intro hu
    have hm : max (0 : ℝ) u = 0 := max_eq_left (by linarith)
    have hn : min (-1 : ℝ) l = l := min_eq_right (bh.le.trans hu)
    rw [hm, hn] at bz
    rw [hm, mul_zero, map_zero, sub_zero] at dz
    have dj := resolved_gain.mp r
    rw [d, profile_gain aa box, min_self, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      sub_self, mul_zero, map_zero, sub_zero] at dj
    have bl := bz.low (tr.place_at (-1))
    have br := bz.high (tr.place_at (-1))
    have he : max l (min 0 (-1)) = -1 := by
      rw [min_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right (bh.le.trans hu)]
    rw [he] at bl br
    have hg := gain_chop b Z (Digit.place K (-1))
    have ht := b.gain_le (J := J) (K := fun i => (Z i).high (Digit.place K (-1) i))
      (by rw [br.coordLo, box.coordLo]) (by rw [br.coordHi, box.coordHi])
    apply gain_low
    refine le_trans (b.gain_le (K := fun i => (Z i).low (Digit.place K (-1) i))
      (by rw [bl.coordLo, bh.coordLo]) (by rw [bh.coordHi, bl.coordHi]; exact algebraMap_mono _ hu)) ?_
    rw [dz] at hg
    rw [dj] at ht
    linear_combination ht - hg
  · intro hl
    have hn : min (-1 : ℝ) l = -1 := min_eq_left hl
    rw [hn] at bz
    rw [gain_high bh, map_mul, map_sub, ← bh.coordHi, ← bh.coordLo]
    apply le_antisymm (b.gain_bound H)
    have he := b.gain_sub_le (J := H) (K := Z) (.of_forall fun _ => le_sup_right)
    rw [bz.coordHi, bz.coordLo] at he
    simp only [map_mul, map_neg, map_one] at dz he ⊢
    linear_combination he - dz

end AbsoluteHodge.Bridge.PP
