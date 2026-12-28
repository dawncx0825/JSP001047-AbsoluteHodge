module
public import Bridge.KernelIntegral
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk.KernelLattice
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]


variable {p : ℕ} [Fact p.Prime] {H : Hall} {X : HodgeSystem p H I} {Y : HodgeSystem p H J}
    {f : X.Map Y} (c : KernelLattice f.β K)

/-- The dock relation at a change of marking, as in SubspaceSystems. -/
theorem at_dock (f : X.Map Y) (s t : H.Mark) (e : H.loc s = H.loc t) :
    (Y.shift s t e).val * f.β = f.β * (X.shift s t e).val := by
  apply Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective
  have d := f.ar s t (H.dock e)
  rw [Y.tr_dock,X.tr_dock] at d
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul]
  exact d

def arithmetic : ArithmeticSystem p H K where
  tr s t r := c.act (X.tr s t r) (f.ar s t r)
  shift s t e := c.act (e := RingHom.id ℚ) (h := Y.shift s t e) (X.shift s t e) (at_dock f s t e)
  continuous_tr s t := by
    have hh := Units.continuous_iff.mp (X.continuous_tr s t)
    rw [Units.continuous_iff]
    constructor
    · change Continuous fun r => c.proj.map (algebraMap ℚ ℚ_[p]) * (X.tr s t r).val *
        c.inc.map (algebraMap ℚ ℚ_[p])
      exact (continuous_const.matrix_mul hh.1).matrix_mul continuous_const
    · change Continuous fun r => c.proj.map (algebraMap ℚ ℚ_[p]) * (X.tr s t r)⁻¹.val *
        c.inc.map (algebraMap ℚ ℚ_[p])
      exact (continuous_const.matrix_mul hh.2).matrix_mul continuous_const
  tr_trans s t u r d := by
    apply Units.ext
    change c.block (algebraMap ℚ ℚ_[p]) (X.tr s u (r.trans d)) = c.block _ (X.tr t u d) * c.block _ (X.tr s t r)
    rw [c.block_mul (f.ar s t r),X.tr_trans]
  tr_sail s t q := by
    apply Units.ext
    change c.block (algebraMap ℚ ℚ_[p]) (X.tr s t (H.sail (q.map H.loc))) = 1
    rw [X.tr_sail,c.block_one]
  tr_dock s t e := by
    apply Units.ext
    change c.proj.map (algebraMap ℚ ℚ_[p]) * (X.tr s t (H.dock e)).val *
      c.inc.map (algebraMap ℚ ℚ_[p]) =
      (c.proj * (X.shift s t e).val * c.inc).map (algebraMap ℚ ℚ_[p])
    rw [X.tr_dock,Matrix.map_mul,Matrix.map_mul]
    rfl

theorem tr_fixes (h : X.Integral) : c.arithmetic.Integral := by
  intro s t r
  obtain ⟨m,hm⟩ := h s t r
  exact c.integral (f.ar s t r) _ (fun _ _ h => PadicInt.ext h) m hm

theorem betti_fixes (h : X.BettiIntegral) : c.arithmetic.BettiIntegral := by
  intro s t e
  obtain ⟨m,hm⟩ := h s t e
  exact c.integral (e := RingHom.id ℚ) (h := Y.shift s t e) (at_dock f s t e) _
    (by intro a b; simp) m hm

end AbsoluteHodge.Bridge.Disk.KernelLattice
