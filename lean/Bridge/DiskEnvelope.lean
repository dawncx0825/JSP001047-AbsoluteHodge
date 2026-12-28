module
public import Bridge.DiskFlex
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates FlagInterpolation TransverseCharts Station Metric MeasureTheory SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology ContDiff Alphabet

variable [Digit] [Arena.Facts] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    [Fintype I] [DecidableEq I] {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I}
    {F : Ω → ℂ → Tape ℂ I}

omit [Arena.Facts] [B.VanishingBatch] [∀ i, (B.arena i).Spry] [Fintype I] [DecidableEq I] in
theorem disk_range (hp : InScale S.N p) (i : I) : Grid.In S.N (p i,-p i) := by
  obtain ⟨a,b⟩ := hp i
  exact ⟨⟨a,b⟩,neg_le_neg b,by simpa using neg_le_neg a⟩

omit [B.VanishingBatch] [∀ i, (B.arena i).Spry] [DecidableEq I] in
theorem edge_envelope (s : S.Pitched P σ) (hp : InScale S.N p) :
    ∃ r : Ω → ℝ, (∀ u, 0 ≤ r u) ∧
      (∀ u i j, p i + 1 = p j →
        |P.H (S.W.raw (p i,-p i) u) (S.W.raw (p j,-p j) u)| ≤ r u) ∧
      Tendsto (fun u => S.K.height u / Real.log (S.K.height u) * r u) B.U (𝓝 0) := by
  let E := {ij : I × I // p ij.1 + 1 = p ij.2}
  let x (e : E) (u : Ω) :=
    P.H (S.W.raw (p e.val.1,-p e.val.1) u) (S.W.raw (p e.val.2,-p e.val.2) u)
  let a (u : Ω) := S.K.height u / Real.log (S.K.height u)
  refine ⟨fun u => ∑ e : E, |x e u|,fun u => Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_,?_⟩
  · intro u i j h
    exact Finset.single_le_sum (f := fun e : E => |x e u|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨(i,j),h⟩ : E))
  · have h (e : E) : Tendsto (fun u => a u * |x e u|) B.U (𝓝 0) := by
      have hd : Grid.Diag S.N (p e.val.1,-p e.val.1) (p e.val.2,-p e.val.2) := by
        refine ⟨disk_range (S := S) hp _, disk_range (S := S) hp _, ?_⟩
        rw [← e.property]
        simp [Prod.mk_add_mk, add_comm]
      have ht : Tendsto (fun u => a u * x e u) B.U (𝓝 0) := s.energy hd
      have hu := ht.abs
      rw [abs_zero] at hu
      refine hu.congr' ?_
      filter_upwards [S.K.grows (eventually_ge_atTop 1)] with u hu
      have hu' : 0 ≤ a u := div_nonneg (zero_le_one.trans hu) (Real.log_nonneg hu)
      simp [abs_mul,abs_of_nonneg hu']
    simpa only [Finset.sum_const_zero,Finset.mul_sum,a] using
      (tendsto_finsetSum (s := Finset.univ) (fun e _ => h e))

end AbsoluteHodge.Bridge.PP
