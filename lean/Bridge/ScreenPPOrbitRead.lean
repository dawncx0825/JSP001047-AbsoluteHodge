module
public import Bridge.ScreenPPOrbitClose

/-! Stability equates the measurements of the actual flag and the nilpotent orbit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open IteratedPeriods.Monodromy
variable [Digit] [FullBand.Core] {W : Hall} {s : LineSource W}
  {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
  {S : Scale ℕ} {k : LogScale S.U} {C : ℝ} {X : ℕ → W.Mark} {N : ℕ}

def orbitFlag (T : s.C.TangentialMarking) (U : HodgeSystem Digit.val W s.I)
    (k : LogScale S.U) (C : ℝ) (X : ℕ → W.Mark) (θ : ℕ → ℝ) :=
  push (OrbitFrame.variationExp S.U (ray k C θ) (logarithm (T.monC s.V))).val
    (fuse S.U (fun i => (U.fiber (X i)).F))

theorem orbit_fits_state (h : T.Tuning 0 s.V U) (hc : 0 < C)
    (hx : Tendsto X S.U (𝓝 W.zero)) (θ : ℕ → ℝ)
    (plays : s.chart.Plays N) (wt : s.I → ℤ) (t : Tint S k N) (ht : t.c < C) :
    let F := orbitFlag (S := S) T U k C X θ
    let G := fuse S.U (fun i => T.flag s.V (X i) (ray k C θ i))
    Fits N F ∧ t.L.state (.one wt F) = t.L.state (.one wt G) := by
  intro F G
  obtain ⟨M,hu,eq,err⟩ := orbit_closeness (k := k) h hc hx θ
  have hg : Fits N G := by
    have e := shore_flag (s := s) (T := T) (k := k) hc _ hx θ
    refine (congrArg (Fits N) e).mp ?_
    exact fuse_fits (.of_forall fun i => plays.fits _)
  have hf : Fits N F := by
    have p := hg.push (A := M⁻¹) (Matrix.isUnit_nonsing_inv_iff.mpr hu)
    change push M F = G at eq
    rw [← eq,push_left hu] at p
    exact p
  obtain ⟨d,h₀,h₁⟩ := exists_between ht
  refine ⟨hf,t.lights.stable (fun _ => hf) (fun _ => hg) rfl h₀ ?_⟩
  intro r
  exact ⟨M,eq,fun i j => (err d h₁ t.ξ r i j).mist⟩

set_option maxHeartbeats 480000 in
lemma reading_congr {n : Type} [DecidableEq n] [Fintype n]
    {t : Tint S k N} {x y : Score S n} (g : x.g = y.g)
    (eq : t.L.state x.pack = t.L.state y.pack) (R : ℕ → Region) [S.Brief R] :
    t.reading x R = t.reading y R := by
  have e : t.obj R x.pack = t.obj R y.pack := by
    apply Subtype.ext
    exact congrArg (fun z => z.onBand R) eq
  rw [Tint.reading,Tint.reading,g,e]

end AbsoluteHodge.Bridge.Disk.LineSource
