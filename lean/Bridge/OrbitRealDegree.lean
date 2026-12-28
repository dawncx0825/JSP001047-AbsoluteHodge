module
public import Bridge.OrbitRealTrail
public import Bridge.OrbitRealSound
public import Bridge.OrbitRealPure

/-! Apply the comparison theorem in a specified degree, before adjoining
the trivial coordinate, dualizing, or twisting. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Filter
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic
attribute [local instance] binary

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {p : ℕ}
    {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → W.A}
    {X : Panel 2 W I} {b : I → qFiber Y (2*(p:ℤ)) W.zero}
    {v : qFiber Y (2*(p:ℤ)) W.zero} {B : Pairing I}
    {Z : Screen W (Option I)}

theorem rowPanel_integral (h : X.toArithmeticSystem.Integral) (p : ℤ) :
    (rowPanel X p).toArithmeticSystem.Integral :=
  rowSystem_integral h p

variable [HorizontalClosure] [Arena.Facts]

theorem trailFixedQ_of_degree (hb : BettiColumns hY X.toArithmeticSystem b)
    {u : I → ℚ} (hv : ∑ j, u j • b j = v)
    (hu : (fun i => (u i : ℂ)) ∈ (X.fiber W.zero).F p)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    (hg : B.Pure (fun j => (X.fiber W.zero).F (p+j)))
    (labels : ResidueLabelExistence) (ho : FullOrbitBound) (hz : FullComparisonData Z)
    (ht : UnitTwist Z.ρ (rowPanel_integral int p).onAnchorZ)
    (hc : ∀ (w : I → ℤ) (d : ℚ), Clears u w d →
      ∃ᶠ N in atTop, PositiveAt (markedScreen (rowPanel_integral int p) (mark w)) N) :
    trailFixedQ hY v g := by
  obtain ⟨w,d,hd⟩ := clear_row u
  exact trailFixedQ_of_one_row hY hb hv hd labels ho hz (rowPanel_integral int p) ht
    (rowPanel_sound hx p) (rowPanel_pure (X := X) (p := p) (s := W.zero) hg)
    (rowPanel_hodge (X := X) (s := W.zero) (p := p) (hodge_cleared hd hu))
    (hc w d hd) (rowPanel_system X p)

end AbsoluteHodge.Bridge.Disk
