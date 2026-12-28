module
public import Bridge.ScreenPPOutput
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GridBounds

/-! The comparison grids already provide the band hypotheses used at
the centers. The scale in a display can be any scale tracing k. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds PP
open Schanuel.MovingFlags LimitStates Filter
variable [Digit] [FullBand.Core] [StateSpace.CoreLaw] {V : Chapel} {I : Type}
    {a : ℕ → Hour V I} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi : ℝ} {i : I}

def Deposited (E : ArchCharts V) (d : Device a k N hi i) : Prop :=
  ∀ j, (E j).Stamped d.W ∧
    ∀ ω r x, d.marks ω j r x = (E j).deposit d.W ω r x

lemma profiled {E : ArchCharts V} {d : Device a k N hi i}
    (tr : S.Trace k) (h : Deposited E d) : Profiled k Therm.front d.view := by
  cases S with
  | mk U w hw =>
    change LogScale U at k
    have eq : w = (asScale k).weight :=
      funext fun i => (tr.weight i).trans ((trace_asScale k tr.large).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    exact ⟨⟨d.fervent⟩,fun j => ⟨(E j).cp d.W,(h j).1.good,(h j).2⟩⟩

end AbsoluteHodge.Bridge.K1
