module
public import Bridge.GridSchedule
public import Bridge.OrbitRealSource
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! Only shrinking branches of the original family enter the comparison. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry Matrix Filter
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OrbitFrame Isolate Disk PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws

open PeriodBounds.SchwarzBounds
attribute [local instance] FullBand.Core.holds

open HodgeBounds.FourierGates SurfaceEnergy
attribute [local instance] HorizontalClosure.holds

variable [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]

def Sampled {W : Hall} {n : Type} [Fintype n] [DecidableEq n] (X : Screen W n) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (L : J → LineSource W),
    ∀ᶠ N in atTop, LineSource.BoundaryTest L X N (Ultrafilter.of atTop)

def TwoSchedules {W : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 W n}
    (int : X.toArithmeticSystem.Integral) (p : ℕ) (w : n → ℤ) (C : GL (Option n) W.A) : Prop :=
  (∃ wt, Sampled (PanelScreen.screen (raised_integral (rowPanel_integral int p) p) wt)) ∧
    Sampled (variableScreen (rowPanel_integral int p) C (mark w))

theorem TwoSchedules.displays {W : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 W n}
    {int : X.toArithmeticSystem.Integral} {p : ℕ} {w : n → ℤ} {C : GL (Option n) W.A}
    (h : TwoSchedules (X := X) int p w C) (ii : Complex.I ∈ W.E) (hx : X.Sound) :
    VariableDisplays (X := X) int p w C := by
  obtain ⟨⟨wt,J,f,e,L,l⟩,K,i,j,M,m⟩ := h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hs := rowPanel_sound hx p
  have fit := PanelScreen.screen_fits (raised_integral (rowPanel_integral int p) p)
    wt (raised_sound hs p)
  have fit' := variable_fits (rowPanel_integral int p) hs C (mark w)
  exact ⟨⟨u,PP.floor,wt,hu,LineSource.full_scheduled L _ hu ii fit l⟩,
    ⟨u,hu,(LineSource.full_scheduled M _ hu ii fit' m).frequently⟩⟩

def ScheduledReadings : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
  ∀ (H : Hall) (F : Pass H V) (C : GL (Option (Fin n)) H.A),
    F.Pointed → Function.Injective H.a → Complex.I ∈ H.E →
    GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P V.zero)⁻¹ →
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧
      TwoSchedules (X := X.pull (F.comp g)) (int.pull (F.comp g)) p w
        (GeneralLinearGroup.map g.ψ C)

theorem joint_of_schedules (h : ScheduledReadings) : JointComparison := by
  apply joint_of_tests
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw H F C hF hj ii hC
  obtain ⟨D,g,hg',s⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int w hw H F C hF hj ii hC
  exact ⟨D,g,hg',s.displays (g.le ii) (hx.pull (F.comp g))⟩

end AbsoluteHodge.Bridge


