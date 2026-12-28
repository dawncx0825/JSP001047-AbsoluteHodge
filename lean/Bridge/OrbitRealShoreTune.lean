module
public import Bridge.OrbitRealShoreInvariance

/-! Schmid limits with arithmetic transport at a marked cusp. Each finite étale test uses its own normalization power. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking)

theorem center_exists (B : FiniteEtale.{0} C.W.A) : Nonempty (Center T B) := by
  have : RootLaw := K1.root_law
  let f := C.toTab 0 (C.clearAt_hole T.cusp)
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Smooth ℚ H.E := .mk
  have : Algebra.Smooth ℚ H.A := Algebra.Smooth.comp ℚ H.E H.A
  obtain ⟨e,h⟩ := RootLaw.exists_mild (chart T) f B
  have heal : (rootChart T e).Healed (enter T e) B := RootLaw.heal_pow (chart T) f B e h
  exact ⟨centerOf T e B heal (acts_at_zero heal)⟩

def centers : Centers T := fun B => Classical.choice (center_exists T B)

theorem tune {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {w : ℤ} {Y : HodgeSystem p C.W I} (v : Y.IntegralVariation w)
    (nil : IsNilpotent (T.monC Y - 1)) : ∃ U, T.Tuning w Y U :=
  tuned (centers T) v nil

theorem source_block [Digit] (s : LineSource H) (S : s.C.TangentialMarking)
    (h : s.C.aux = 1) (nil : IsNilpotent (S.monC s.V - 1)) :
    ∃ U, S.Block s.V U := by
  obtain ⟨U,g⟩ := tune S s.h nil
  exact ⟨U,h,s.hl,g,s.g⟩

end AbsoluteHodge.Bridge.Disk.Shore
