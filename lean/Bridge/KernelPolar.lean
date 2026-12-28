module
public import Bridge.KernelHodge
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizationOperations
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk.KernelLattice
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]


variable {p : ℕ} [Fact p.Prime] {H : Hall} {X : HodgeSystem p H I} {Y : HodgeSystem p H J}
    {f : X.Map Y} (c : KernelLattice f.β K)

theorem variation {w : ℤ} (h : X.IntegralVariation w) : c.system.IntegralVariation w := by
  obtain ⟨B,hB⟩ := h.polar
  have a := hB.glow.sub c.inclusion c.mono
  obtain ⟨P,_,_,hp⟩ := a.exists_polar B.L (by
    intro x
    change ((X.fiber x).F _).comap _ = ⊤
    rw [show (X.fiber x).F (-B.L : ℤ) = ⊤ from (hB.anti x).1.top,Submodule.comap_top]) (by
    intro x
    change ((X.fiber x).F _).comap _ = ⊥
    rw [show (X.fiber x).F ((B.L : ℤ)+1) = ⊥ from (hB.anti x).1.bot,Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (c.inj _))
  exact ⟨c.tr_fixes h.integral,c.betti_fixes h.bettiIntegral,c.horiz h.horizontal,P,hp⟩

end AbsoluteHodge.Bridge.Disk.KernelLattice
