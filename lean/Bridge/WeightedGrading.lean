module
public import Bridge.WeightedMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-! Move both filtrations by transporting the Deligne pieces together. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation SchwarzBounds
variable {n : Type} [Fintype n] [DecidableEq n] {W : Hall} {w : n → ℤ}

def AdaptedWeight (M : MHS n) (w : n → ℤ) : Prop :=
  ∀ i, M.W (-i) = std (-w) i

theorem grading_motion {M : W.Mark → MHS n}
    (h : HodgeConvergence (𝓝 W.zero) M (M W.zero)) (a : AdaptedWeight (M W.zero) w) :
    AlongWeight (W := W) (fun s => (M s).F) w := by
  intro u z hz
  obtain ⟨g,t,eq⟩ := h.exists_grading_transport
  have lim := (Units.continuous_val.tendsto (1 : GL n ℂ)).comp t
  refine ⟨fun j => (g (z j)).val,lim.comp hz,?_⟩
  filter_upwards [hz.eventually eq,hz.eventually h.wt] with j e wt
  constructor
  · funext p
    change ((M W.zero).F p).map (g (z j)).val.mulVecLin = (M (z j)).F p
    rw [(M W.zero).F_eq,(M (z j)).F_eq]
    exact e _
  · apply maps_std.mp
    apply push_le.mp
    intro i
    change ((std (-w) i).map (g (z j)).val.mulVecLin) ≤ std (-w) i
    rw [← a i]
    have hw : ((M W.zero).W (-i)).map (g (z j)).val.mulVecLin = (M (z j)).W (-i) := by
      rw [(M W.zero).W_eq,(M (z j)).W_eq]
      exact e _
    rw [hw,wt]

theorem along_horizontal {p : ℕ} [Fact p.Prime] {X : HodgeSystem p W n}
    (h : X.Horizontal) (a : AdaptedWeight (X.fiber W.zero) w) :
    AlongWeight (W := W) (fun s => (X.fiber s).F) w :=
  grading_motion (h.hodgeConvergence W.zero) a

end AbsoluteHodge.Bridge.OrbitFrame
