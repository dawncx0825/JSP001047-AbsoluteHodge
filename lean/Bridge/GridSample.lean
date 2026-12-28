module
public import Bridge.ScreenPPSlide

/-! A moving frame at each sample suffices for a boundary input. The
chosen point can depend on the turn; the sector chart cannot. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.Device
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open FlagInterpolation HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena MarkedSystems Puiseux Matrix
variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} (D : O → ∀ z, Device a k N hi z) (j : V.J)
    (x : Output a S (V.RankI j)) (A : World D lo → ℕ → ℂ → Tape ℂ (V.RankI j))
    (r : ℕ → Region) [S.Brief r]

lemma inside_stage (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo) (m : Stage V)
    {g : World D lo} (τ : (staging D lo C).Turn g) :
    ∀ᶠ i in S.U, (τ.s i,sectorW (C * k.height i) (τ.θ i)) ∈ pod m.size m.r := by
  have grow := (tendsto_rpow_atTop hl).comp k.grows
  have grow' := k.grows.const_mul_atTop hc
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).eventually (gt_mem_nhds m.size_pos)
  have small' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow').eventually (gt_mem_nhds m.good)
  filter_upwards [τ.circle,small,small'] with i hi h h'
  refine ⟨?_,?_⟩
  · simp only [hi,Lineup.radius]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg
      (Real.rpow_le_rpow_of_exponent_le (tr.one_lt i).le ((g.bounds i).1)))) h
  · simpa only [norm_sectorW,Function.comp_apply] using h'


def BoundaryCode (b : ∀ i, (a i).SectorChart j (r i).len) (C : ℝ) : Prop :=
  ∀ g (τ : (staging D lo C).Turn g), ∃ y : ℕ → (V.f j).P.Y,
    Raw.Shows (B := g.tint.B) (fun i => g.dev.marks i j (r i) (y i))
      (g.tint.obj r (slice (g.output x) (A g) τ.s).pack).val ∧
    ∀ᶠ i in S.U,
      let w := sectorW (C * k.height i) (τ.θ i)
      Equivariant (g.dev.marks i) j (r i) ∧
      (a i).At (g.dev.pick i) j (τ.s i) (q w) (y i) ∧
      (b i).Sends (g.dev.pick i) (τ.s i) w (y i)
        (GeneralLinearGroup.map (PadicInt.toZModPow (r i).len) ((g.output x).g i))

theorem sample_pre (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo)
    (h : HeightSpread S.U a)
    {b : ∀ i, (a i).SectorChart j (r i).len} (u : BoundaryCode D j x A r b C) :
    (staging D lo C).Pre (fun p =>
      p.1.tint.reading (slice (p.1.output x) (A p.1) p.2.s) r) := by
  obtain ⟨m,ok⟩ := staged_height h
  refine .base (.seed b ?_)
  rintro ⟨g,τ⟩
  obtain ⟨y,showing,eq⟩ := u g τ
  apply (Raw.Shows.run showing (fun i => relay (r i) ((g.output x).g i))).congr_eventually
  filter_upwards [eq,ok,inside_stage D tr hc hl m τ] with i hi ha hu
  let z := sectorW (C * k.height i) (τ.θ i)
  change run (relay (r i) ((g.output x).g i)).toEquiv (g.dev.marks i j (r i) (y i)) =
    (g.dev.arch i).shift ((a i).notesAt Therm.front (g.dev.marks i) (g.dev.pick i) (τ.s i)
      z j (r i) (b i)) Therm.front.l
  obtain ⟨hm,hy,send⟩ := hi
  have ec := code_eq (b i) ha hu hy send
  rw [independent hm ha _ _ hu hy,Hour.noteAt,Arena.shift_shift,neg_add_cancel,Arena.shift_zero]
  change (b i).code (g.dev.pick i) (τ.s i) z (y i) = _ at ec
  rw [ec]
  rfl

end AbsoluteHodge.Bridge.PP.Device
