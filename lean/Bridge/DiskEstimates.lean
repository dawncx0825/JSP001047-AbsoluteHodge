module
public import Bridge.DiskEnvelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open SchwarzBounds Filter LimitStates FlagInterpolation TransverseCharts Station Metric MeasureTheory SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology ContDiff Alphabet

variable [Digit] [Arena.Facts] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    [Fintype I] [DecidableEq I] {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I}
    {F : Ω → ℂ → Tape ℂ I}

theorem frame_estimates [Schwarz] [Vec.Density] (s : S.Pitched P σ) (m : Vec.Matches P)
    (hp : InScale S.N p) {C : ℝ}
    (cam : ∀ᶠ u in B.U, ∃ Q, Steady (F u) p Q (g u) C)
    {r : Ω → ℝ} (hr : ∀ u, 0 ≤ r u)
    (env : ∀ u i j, p i + 1 = p j →
      |P.H (S.W.raw (p i,-p i) u) (S.W.raw (p j,-p j) u)| ≤ r u)
    {x : ∀ u, ℂ → ComplexState (B.arena u) t I}
    (hx : ∀ᶠ u in B.U, x u = picture S p g u ∨
      ∃ D : Matrix I I ℂ, IsUnit D ∧ x u = fun z => (picture S p g u z).wire D)
    (T : ∀ u, Form (ComplexState (B.arena u) t I)) (ht : ∀ u, Vec.Appraisal (T u)) :
    ∀ᶠ u in B.U,
      LipschitzOnWith (2 * Real.exp (σ (Nat.card I) * S.K.height u) * C^2).toNNReal
        (x u) (closedBall 0 1) ∧
      (∫ z in ball 0 1, (T u).cost (x u) z) ≤ Vec.tag I * (C^2)^2 * Real.pi * r u := by
  have mx : ∀ᶠ u in B.U, ∀ i, (S.W.raw (p i,-p i) u).Maxwell :=
    eventually_all.mpr fun i => (s.good (disk_range (S := S) hp i)).maxwell
  filter_upwards [cam,hx,mx,s.rate (fun i => (p i,-p i)) (disk_range (S := S) hp)]
    with u hc he hm ho
  obtain ⟨Q,h⟩ := hc
  have a := Vec.Density.atA.disk m (fun i => S.W.raw (p i,-p i) u) hm ho
    (T u) (ht u) (g := fun z => (g u z).val)
    (fun z hz => ((h.smooth z hz).of_le (by decide)).contDiffWithinAt)
    (fun z _ => ((Matrix.isUnit_iff_isUnit_det _).mp (g u z).isUnit).ne_zero)
    (L := C^2) (hr u)
    (fun z hz => steady_flex h (ball_subset_closedBall hz) (fun i => S.W.raw (i,-i) u)
      (fun i j e => (le_abs_self _).trans (env u i j e)))
  rcases he with e | ⟨D,d,e⟩
  · rw [e]
    exact ⟨a.1,a.2.1⟩
  · rw [e]
    have b := a.2.2 D ((Matrix.isUnit_iff_isUnit_det _).mp d).ne_zero
    exact ⟨b.1, b.2.trans_le a.2.1⟩

end AbsoluteHodge.Bridge.PP
