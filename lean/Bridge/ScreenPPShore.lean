module
public import Bridge.ScreenPPSpun
public import Bridge.ScreenPPChartSeed
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-! Use the normalized strip in the actual filtration and put the winding in the integral return code. The only analytic input concerns polarized frames along bounded sectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology

variable [Digit] {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
    {S : Scale ℕ} (k : LogScale S.U) (C : ℝ) (wt : s.I → ℤ)

def AtShore (s : LineSource W) (T : s.C.TangentialMarking) (k : LogScale S.U)
    (C : ℝ) (wt : s.I → ℤ) : Prop :=
  ∀ X : ℕ → W.Mark, Tendsto X S.U (𝓝 W.zero) → ∀ θ : ℕ → ℝ,
    Tempered (S := S) k wt (fun _ => s.h.polar.choose)
       (fun i => T.flag s.V (X i) (strip (sectorW (C * k.height i) (θ i))))

open Classical in
def shoreMark (T : s.C.TangentialMarking) (x : W.Mark) (z : ℂ) : s.D.P.Y :=
  if h : s.C.Good x z then seatAt T x (strip z) (shifted h (spin z))
  else seatAt T x _ (s.C.exists_good T.cusp x).choose_spec

lemma shoreMark_eq {x : W.Mark} {z : ℂ} (h : s.C.Good x z) :
    shoreMark T x z = seatAt T x (strip z) (shifted h (spin z)) := by
  rw [shoreMark,dite_eq_left h]

lemma shore_good (hc : 0 < C) (X : ℕ → W.Mark) (h : Tendsto X S.U (𝓝 W.zero))
    (θ : ℕ → ℝ) : ∀ᶠ i in S.U, s.C.Good (X i) (sectorW (C * k.height i) (θ i)) := by
  have a := Real.tendsto_exp_neg_atTop_nhds_zero.comp (k.grows.const_mul_atTop hc)
  have b := ((s.C.continuous_r.comp W.loc.continuous).tendsto W.zero).comp h
  simpa only [Cage.Good,norm_sectorW,Function.comp_apply] using
    a.eventually_lt b (s.C.r_pos s.hc (W.loc W.zero))

variable {k C wt}

lemma AtShore.frames (f : AtShore s T k C wt) (hc : 0 < C)
    (X : ℕ → W.Mark) (h : Tendsto X S.U (𝓝 W.zero)) (θ : ℕ → ℝ) :
    let y := fun i => shoreMark T (X i) (sectorW (C * k.height i) (θ i))
    Tempered (S := S) k wt (s.chart.B ∘ y) (s.chart.F ∘ y) := by
  intro y d g hg
  apply f X h θ d g
  filter_upwards [hg,shore_good (s := s) k C hc X h θ] with i hi e
  change IteratedPeriods.PolarizedFlagFrame s.h.polar.choose
    (s.chart.F (shoreMark T (X i) (sectorW (C * k.height i) (θ i)))) (d i) (g i) at hi
  rw [shoreMark_eq e] at hi
  exact hi

lemma shore_flag (hc : 0 < C) (X : ℕ → W.Mark) (h : Tendsto X S.U (𝓝 W.zero)) (θ : ℕ → ℝ) :
    let y := fun i => shoreMark T (X i) (sectorW (C * k.height i) (θ i))
    fuse S.U (s.chart.F ∘ y) =
      fuse S.U (fun i => T.flag s.V (X i) (strip (sectorW (C * k.height i) (θ i)))) := by
  intro y
  apply fuse_congr
  filter_upwards [shore_good (s := s) k C hc X h θ] with i hi
  simp only [Function.comp_apply,y,shoreMark_eq hi]
  rfl

variable {Z : Type} (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
def shoreScore (S : Scale ℕ) (k : LogScale S.U) (C : ℝ) (wt : s.I → ℤ)
    (ht : T.Reach s.V.toArithmeticSystem U.toArithmeticSystem)
    (b : ℕ → MarkedOrbitBranch W Z) {i : Z} (u : ∀ n, Pick (b n).leaf i)
    (θ : ℕ → ℝ) : Score S s.I :=
  let z := fun n => sectorW (C * k.height n) (θ n)
  let F := fuse S.U (fun n => T.flag s.V ((b n).plays (u n)) (strip (z n)))
  ⟨wt,F,F,fun n => winding T (z n) * viaZ ht (b n) (u n)⟩

lemma shore_pack (b : ℕ → MarkedOrbitBranch W Z) {i : Z} (u : ∀ n, Pick (b n).leaf i)
    (θ : ℕ → ℝ) :
    (shoreScore S k C wt ht b u θ).pack =
      .one wt (fuse S.U fun n => T.flag s.V ((b n).plays (u n))
        (strip (sectorW (C * k.height n) (θ n)))) := by
  unfold shoreScore Score.pack Pack.one Pack.two
  congr 1
  funext r
  fin_cases r <;> rfl

end AbsoluteHodge.Bridge.Disk.LineSource
