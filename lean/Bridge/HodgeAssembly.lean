module
public import Bridge.HodgePass
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk Disk.LineSource
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds HodgeBounds.FourierGates SurfaceEnergy
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws FullBand.Core.holds
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {X : Panel 2 W I}
    {p : ℕ} {int : X.toArithmeticSystem.Integral}

/-- The two sources have independent choices of grids and exponents. -/
def Sources (X : Panel 2 W I) (p : ℕ) : Prop :=
  Complex.I ∈ W.E ∧
  (∃ s, LineData (raised (rowPanel X p) p).toHodgeSystem s) ∧
  ∃ t, LineData (rowPanel X p).toHodgeSystem t

def SeedCase (X : Panel 2 W I) (p : ℕ) : Prop :=
  Complex.I ∈ W.E ∧ SingleOffers W ∧
  (raised (rowPanel X p) p).toHodgeSystem.Seeded ∧
  (rowPanel X p).toHodgeSystem.Seeded

theorem sources_of_seeds (h : SeedCase X p) : Sources X p :=
  ⟨h.1,line_of_seed h.2.2.1 h.2.1,line_of_seed h.2.2.2 h.2.1⟩

theorem sources_lines (h : Sources X p)
    (wt : SingleWeight (X.fiber W.zero) (2*(p:ℤ))) : TwoLines (X:=X) int p := by
  obtain ⟨ii,c,t,l⟩ := h
  exact ⟨ii,c,t,l,(diagonal_of_line l (rowPanel_integral (X := X) int p)
    (single_row (X:=X) (s:=W.zero) (p:=p) wt).adapted).frequently⟩

def CommonSpreading (goal : ∀ {W : Hall} {I : Type} [Fintype I] [DecidableEq I],
    Panel 2 W I → ℕ → Prop) : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (_int : X.toArithmeticSystem.Integral)
    (H : Hall) (F : Pass H V), F.Pointed → Function.Injective H.a →
    ∃ (D : Hall) (f : Pass D H), f.Pointed ∧
      goal (X.pull (F.comp f)) p

abbrev SourceSpreading := CommonSpreading @Sources
abbrev SeedSpreading := CommonSpreading @SeedCase

theorem lines_of_sources (h : SourceSpreading) : LineSpreading := by
  intro V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  obtain ⟨D,f,hf,data⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  obtain ⟨B,hB⟩ := projective_glow.polar_single (Y := asSFT Y) Y.smooth (asSFT_projective Y hY)
    m hm.toDefinesRail
  exact ⟨D,f,hf,sources_lines (X:=X.pull (F.comp f)) (p:=p) (int:=int.pull (F.comp f))
    data (hB.weight ((F.comp f).lift D.zero))⟩

theorem absolute_of_sources (h : SourceSpreading) : JSP001047 :=
  absolute_of_lines (lines_of_sources h)

theorem absolute_of_seeded_rows (h : SeedSpreading) : JSP001047 := by
  apply absolute_of_sources
  intro V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  obtain ⟨D,f,hf,data⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  exact ⟨D,f,hf,sources_of_seeds data⟩

#print axioms sources_lines
#print axioms absolute_of_sources
#print axioms absolute_of_seeded_rows
#check absolute_of_sources
#check absolute_of_seeded_rows
end AbsoluteHodge.Bridge.RankTest
