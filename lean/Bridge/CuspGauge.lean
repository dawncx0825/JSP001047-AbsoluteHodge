module
public import Bridge.CuspWeight
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskGaugeLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-! Test Hodge compatibility along just one sequence in the log sector. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems SchwarzBounds
open IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Topology Matrix.Norms.Operator
set_option maxHeartbeats 1100000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : MHS I} {L : MHS J} {T : Mat J} {f : ℂ → Filtration J}
    {B : Matrix J I ℂ}


def NegativeLifts (M : MHS I) (T : Mat J) (B : Matrix J I ℂ) : Prop :=
  ∀ a : ℤ, a < 0 → ∀ v ∈ M.W a, ∃ y, (logarithm T)^(-a).toNat *ᵥ y = B *ᵥ v

def Approaches (M : MHS I) (T : Mat J) (f : ℂ → Filtration J)
    (B : Matrix J I ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ a : ℤ, ∀ v ∈ M.F a, ∃ u : ℕ → (J → ℂ),
    Tendsto u atTop (𝓝 (B *ᵥ v)) ∧ ∀ᶠ k in atTop,
      u k ∈ push (NormedSpace.exp (-z k • logarithm T)) (f (z k)) a

theorem hom_of_along (lim : SchwarzBounds.Limit 0 T f L)
    (rat : IsRationalPoint ℚ B) (fixed : T * B = B)
    (neg : NegativeLifts M T B) {z : ℕ → ℂ}
    (hz : Tendsto (fun k => (z k).im) atTop atTop) (app : Approaches M T f B z) :
    M.IsHom L B := by
  refine ⟨rat,fun a => ?_,fun a => ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (invariant_step lim fixed v a).mpr fun ha => neg a ha v hv
  · rintro _ ⟨v,hv,rfl⟩
    have near : Tendsto z atTop (comap Complex.im atTop) := tendsto_comap_iff.mpr hz
    have g := (lim.extend.convergesByGauges one_pos).comp near
    obtain ⟨u,hu,mem⟩ := app a v hv
    exact g.mem_of_tendsto hu mem

#print axioms hom_of_along
end AbsoluteHodge.Bridge.Disk.Shore
