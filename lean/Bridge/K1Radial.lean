module
public import Bridge.K1SlotBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Envelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SheetBounds

/-! Radial calibration at one phase. The macroscopic squared radius at every
mesh is exact. The only error in its comparison to the seed comes from the
payout on the original block and a vanishing replica error. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating Arena
open OAI.Analysis.Harmonic
open scoped Alphabet

private lemma sq_close {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (h : |a ^ 2 - b ^ 2| < d ^ 2) : |a - b| ≤ d := by
  apply (sq_le_sq₀ (abs_nonneg _) hd.le).mp
  rw [sq_abs]
  rcases le_total a b with hab|hab
  · nlinarith only [(abs_lt.mp h).1,mul_nonneg ha (sub_nonneg.mpr hab)]
  · nlinarith only [(abs_lt.mp h).2,mul_nonneg hb (sub_nonneg.mpr hab)]

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r} {δ ε : ℝ} {θ : Torus}

theorem radial_tendsto :
    Tendsto (fun b => s.radial b θ) r.season.L
      (𝓝 (dist (s.seed θ) (r.G.tile s.X 0) / √(Real.log F.k))) := by
  have h := r.jointEstimate
  have d := (h.distance (r.season.rings_act (s.seed θ)) (h.zero s.X)).div_const (√(Real.log F.k))
  simpa only [Study.radial,Study.value,F.mac_unit,div_div] using d

theorem radial_budget (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J')
    (hd : 0 < δ)
    (budget : |dist (s.seed θ) (r.G.tile s.X 0)^2 -
        (s.J^2 * width s.L + s.J'^2 * width s.H)| < δ^2 * Real.log F.k) :
    ∀ᶠ b in r.season.L, |s.radial b θ - s.amp b.n| ≤ δ := by
  let v := s.J^2 * width s.L + s.J'^2 * width s.H
  have ht := ((((radial_tendsto (s := s) (θ := θ)).pow 2).sub_const (v / Real.log F.k))).abs
  have hlim : |(dist (s.seed θ) (r.G.tile s.X 0) / √(Real.log F.k))^2 -
      v / Real.log F.k| < δ^2 := by
    rw [div_pow,Real.sq_sqrt (Real.log_pos hk).le,← sub_div,abs_div,
      abs_of_pos (Real.log_pos hk),div_lt_iff₀ (Real.log_pos hk)]
    exact budget
  filter_upwards [ht.eventually (gt_mem_nhds hlim)] with b hb
  apply sq_close (div_nonneg dist_nonneg (uMac_pos hk _).le) (s.amp_nonneg hk _) hd
  rw [(s.ruler hk hJ hJ').amp]
  exact hb

theorem radial_of_payout [Facts] [AddCommGroup s.X] {t : Therm}
    {x : F.A s.X} (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : s.J' = s.J + t.width)
    (hd : 0 < δ) (small : t.width * (2*s.J + t.width) * ε < δ^2)
    (hs : s.seed θ = debut r.G t s.J x)
    (hp : Payout t x (width s.H) (ε * Real.log F.k)) :
    ∀ᶠ b in r.season.L, |s.radial b θ - s.amp b.n| ≤ δ := by
  have hW : width s.X - width s.H = width s.L := by
    rw [width_congr s.partition,sub_eq_iff_eq_add]
    unfold width
    rw [Nat.card_prod,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  apply radial_budget hk hJ (hJ'.symm ▸ add_nonneg hJ t.width_nonneg) hd
  have h := hp.debut_zero r.G hJ
  rw [hW,←hs,←hJ',←mul_assoc] at h
  exact h.trans_lt (mul_lt_mul_of_pos_right small (Real.log_pos hk))

end AbsoluteHodge.Bridge.K1
