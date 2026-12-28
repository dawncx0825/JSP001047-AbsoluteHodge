module
public import Bridge.HodgeFine
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-! Reduction to the pure diagonal case of OpenAI, Monodromy and
algebraic relations among periods, Theorem 5.5, on a common spreading.
No lower bound for the active increment is needed in either application. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary arena_laws
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 170000
local notation "Z₂" => ℤ_[2]
local notation "Key" => InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I] {W : Hall}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]

open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open PeriodBounds.GeometricFamilies
open scoped BSD.Common.Analytic

variable {X : Panel 2 W I}

theorem scheduled_of_compares {V : Screen W I} {R : ComparisonCondition}
    (h : V.Compares R) (want : Prop) :
    ∀ᶠ n in atTop, FullAt (Ultrafilter.of atTop) want (fun _ => 0)
      (fun _ : Unit => V) n := by
  filter_upwards [show ∀ᶠ N in atTop, ComparesAt R (fun _ : Unit => V) N from h] with n hn
  apply WeakAt.fullDirect (Ultrafilter.of_le _)
  intro S K _eq scale Z _ _ α lo hi b win bill cl D _ q hq
  obtain ⟨ans,ok⟩ := hn scale win bill cl q hq
  exact ⟨ans,ok.common,fun j => (ans.tint j).lights.nonneg,ok.agree,fun _ => ok.profile⟩

def OnHodge (V : Screen W I) : Prop := ∃ R, V.Compares R

def Both (int : X.toArithmeticSystem.Integral) (p : ℕ) : Prop :=
  OnHodge (PanelScreen.screen (raised_integral (rowPanel_integral int p) p)
    (fun _ => 2*(p:ℤ))) ∧
  OnHodge (PanelScreen.screen (rowPanel_integral int p) 0)

theorem both_tests {int : X.toArithmeticSystem.Integral} {p : ℕ}
    (h : Both (X := X) int p) (w : I → ℤ) :
    Coarse (X := X) int p ∧
      ∃ᶠ n in atTop, PairAt (PanelScreen.screen (rowPanel_integral int p) 0) n w := by
  obtain ⟨⟨_,c⟩,⟨_,d⟩⟩ := h
  have win : SchwarzBounds.Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
  exact ⟨⟨_,(scheduled_of_compares c False).frequently.mono fun _ f =>
    ⟨_,_,_,win,_,f.duo DoubleTestCriterion.of_prerequisites (Ultrafilter.of_le _) win⟩⟩,
    (scheduled_of_compares d True).frequently.mono fun _ f => pair_of_full (Ultrafilter.of_le _) f⟩

def HodgeSpreading : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (H : Hall) (F : Pass H V), F.Pointed → Function.Injective H.a →
    ∃ (D : Hall) (f : Pass D H), f.Pointed ∧
      Both (X := X.pull (F.comp f)) (int.pull (F.comp f)) p

theorem descend_fine [HorizontalClosure] {D : Hall} (u : Pass D W) (hu : u.Pointed)
    (hx : X.Sound) {p : ℕ} (int : X.toArithmeticSystem.Integral) (w : I → ℤ)
    (hw : (fun j => (w j : ℂ)) ∈ (X.fiber W.zero).F p)
    (fine : ∃ᶠ n in atTop, PairAt (PanelScreen.screen
      (rowPanel_integral (X := X.pull u) (int.pull u) p) 0) n w)
    {ι σ : Type} [Fintype ι] [Fintype σ] {g : ι → D.A} {idx : σ → ι}
    {c : ℕ → Couple D g idx} {k : Stage} {γ α : ℝ} (tr : Trail c k γ α) :
    Fine (fun j => Gamma (rowSystem X.toArithmeticSystem p)
      (u.comp (c j).pass)) k w := by
  have h0 : (fun j => (w j : ℂ)) ∈ ((X.pull u).fiber D.zero).F p := by
    change (fun j => (w j : ℂ)) ∈ (X.fiber (u.lift D.zero)).F p
    rw [hu]
    exact hw
  have r := fine_of_pair (X := X.pull u) (p := p) (c := c) (w := w)
    (rowPanel_integral (X := X.pull u) (int.pull u) p) (rowPanel_sound (hx.pull u) p) h0 fine tr
  simp only [PanelScreen.gamma_pass,rowSystem_pull]
  exact r

theorem pure_of_spreading (h : HodgeSpreading) : PureComparison := by
  let := HorizontalClosure.holds
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw H F hF inj
  obtain ⟨D,f,hf,both⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int H F hF inj
  obtain ⟨coarse,fine⟩ := both_tests (X := X.pull (F.comp f)) (p := p) (int := int.pull (F.comp f)) both w
  refine ⟨D,f,hf,coarse,?_⟩
  intro ι _ g l idx _ _ c k γ α tr
  exact descend_fine (X := X) (p := p) (c := c) (F.comp f) (hF.comp hf) hx int w hw fine tr

theorem absolute_of_hodge_spreading (h : HodgeSpreading) : JSP001047 :=
  absolute_of_pure (pure_of_spreading h)

#print axioms both_tests
#print axioms absolute_of_hodge_spreading
#check absolute_of_hodge_spreading
end AbsoluteHodge.Bridge.RankTest
