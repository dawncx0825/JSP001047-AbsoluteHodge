module
public import Bridge.HodgeGrid
public import Bridge.HodgeFive
public import Bridge.GridWeight
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-! Sufficient arithmetic and geometric hypotheses directly on two
punctured-line realizations of the pure row systems. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk Disk.LineSource
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds HodgeBounds.FourierGates SurfaceEnergy
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws FullBand.Core.holds K1.flag_optics K1.array_recovery
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {X : Panel 2 W I}
    {p : ℕ} {int : X.toArithmeticSystem.Integral}
local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

def LineData (Y : HodgeSystem 2 W I) (s : LineSource W) : Prop :=
  (∃ (T : s.C.TangentialMarking) (U : HodgeSystem 2 W s.I) (w : s.I → ℤ),
    T.Tuning 0 s.V U ∧ AdaptedWeight (U.fiber W.zero) w ∧
      Y.Hidden U (T.mon s.V.toArithmeticSystem)) ∧
    ∀ᶠ N in atTop, Offers (fun _ : Unit => s) N u₀

theorem line_tested {Y : HodgeSystem 2 W I} {s : LineSource W}
    (line : LineData Y s) (y : Y.Integral) {u : I → ℤ} (ay : AdaptedWeight (Y.fiber W.zero) u) :
    ∀ᶠ N in atTop, Tested (fun _ : Unit => s) (weightScreen Y y u) N u₀ := by
  let := SurfaceEnergy.DiskErrorBound.holds.{0,1}
  let := StateCosts.holds
  let := Vec.Meter.holds
  let := Vec.Density.holds
  obtain ⟨⟨T,U,w,h,aw,hY⟩,offer⟩ := line
  exact tested_limit (fun _ : Unit => s) () h aw y ay hY offer

theorem line_of_seed {Y : HodgeSystem 2 W I} (seed : Y.Seeded) (offer : SingleOffers W) :
    ∃ s, LineData Y s := by
  obtain ⟨s,T,U,w,h,aw,hY⟩ := adapted_source seed
  exact ⟨s,⟨T,U,w,h,aw,hY⟩,offer s⟩

def TwoLines (int : X.toArithmeticSystem.Integral) (p : ℕ) : Prop :=
  Complex.I ∈ W.E ∧
  (∃ s, LineData (raised (rowPanel X p) p).toHodgeSystem s) ∧
  ∃ t, LineData (rowPanel X p).toHodgeSystem t ∧
    ∃ᶠ N in atTop, DiagonalGrid (fun _ : Unit => t)
      (PanelScreen.screen (rowPanel_integral int p) 0) N

theorem lines_tests (h : TwoLines (X := X) int p)
    (wt : SingleWeight (X.fiber W.zero) (2*(p:ℤ))) (w : I → ℤ) :
    Coarse (X := X) int p ∧
    ∃ᶠ N in atTop, PairAt (PanelScreen.screen (rowPanel_integral int p) 0) N w := by
  obtain ⟨ii,⟨s,cs⟩,t,ft,prof⟩ := h
  have coarse := line_tested cs (raised_integral (rowPanel_integral int p) p)
    (single_raised (X := X) (s := W.zero) (p := p) wt)
  have fine := line_tested ft (rowPanel_integral int p)
    (u := 0) (single_row (X := X) (s := W.zero) (p := p) wt).adapted
  have hu : (u₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have L := full_center (fun _ : Unit => s) _ hu ii
    (coarse.mono fun _ test => center_of_tested _ _ rfl test)
  have win : SchwarzBounds.Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
  exact ⟨⟨fun _ => 2*(p:ℤ),L.frequently.mono fun _ r =>
    ⟨_,_,_,win,PP.floor,r.duo DoubleTestCriterion.of_prerequisites hu win⟩⟩,
    grid_pair (fun _ : Unit => t) (PanelScreen.screen (rowPanel_integral int p) 0) ii w fine prof⟩

def LineSpreading : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (H : Hall) (F : Pass H V), F.Pointed → Function.Injective H.a →
    ∃ (D : Hall) (f : Pass D H), f.Pointed ∧
      TwoLines (X := X.pull (F.comp f)) (int.pull (F.comp f)) p

theorem pure_of_lines (h : LineSpreading) : PureComparison := by
  let := HorizontalClosure.holds
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw H F hF inj
  obtain ⟨D,f,hf,lines⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  obtain ⟨B,hB⟩ := projective_glow.polar_single (Y := asSFT Y) Y.smooth (asSFT_projective Y hY)
    m hm.toDefinesRail
  obtain ⟨coarse,fine⟩ := lines_tests (X := X.pull (F.comp f)) (p := p) (int := int.pull (F.comp f))
    lines (hB.weight ((F.comp f).lift D.zero)) w
  refine ⟨D,f,hf,coarse,?_⟩
  intro ι _ g l idx _ _ c k γ α tr
  exact descend_fine (X := X) (p := p) (c := c) (F.comp f) (hF.comp hf) hx int w hw fine tr

theorem absolute_of_lines (h : LineSpreading) : JSP001047 :=
  absolute_of_pure (pure_of_lines h)

#print axioms lines_tests
#print axioms absolute_of_lines
#check absolute_of_lines
end AbsoluteHodge.Bridge.RankTest
