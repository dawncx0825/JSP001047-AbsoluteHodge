module
public import Bridge.RankTest
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Apply the two narrowed arithmetic tests to the same geometric system.
Adapted from Bridge.OrbitAssembleFixed, ScreenVariable, ScreenVariableTrail,
JointTarget and MotionTarget. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitMinor Module OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open PeriodBounds.GeometricFamilies
attribute [local instance] binary
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
section
variable [Arena.Facts] {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {v : n → ℤ}
    {G : Filtration (Option n)} {A : Pairing (Option n)} {X Y : Screen W (Option n)}

theorem pair_fixed (labels : ResidueLabelExistence)
    (ho : TwoSidedOrbitBound) (hy : TwoSidedComparisonData Y) (ht : UnitTwist Y.ρ X.ρ)
    (hg : A.Pure G) (hx : Data X (mark v) G)
    (hu : ∀ a, (rationalAction X.ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ arithmetic X.ρ (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v := by
  by_contra bad
  obtain ⟨q,hq,φ,B,hq',_,hφ,hb,hr⟩ := pair_frames ho Y hy X.ρ ht trail v hu bad
  exact exclude_rank labels hg hx trail hq' hφ hb hr

end
section
variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 W n}
variable [Arena.Facts]
theorem slot_data (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) {e : n → ℤ}
    {C : GL n W.A} (hC : GeneralLinearGroup.map (W.eval W.zero) C = (Y.P W.zero)⁻¹)
    (h1 : ∀ x ∈ (Y.fiber W.zero).F 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (hc : ∃ᶠ N in atTop, SlotAt (variableScreen int C e) N) :
    Data (variableScreen int C e) e (Y.fiber W.zero).F :=
  ⟨int.continuous_onAnchorZ,rfl,variable_at_zero int hC e,rfl,variable_moves int hy C e,
    Moves.hodge hy,h1,(hc.and_eventually (variable_fits int hy C e)).mono fun _ h => h.symm⟩

variable {σ ι I : Type} [Fintype σ] [Fintype ι] [Fintype I] [DecidableEq I] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {M : Panel 2 W (Option I)} {A : Pairing (Option I)} {v : I → ℤ}
    {Z : Screen W (Option I)}

theorem pair_gamma (labels : ResidueLabelExistence)
    (ho : TwoSidedOrbitBound) (hz : TwoSidedComparisonData Z)
    (int : M.toArithmeticSystem.Integral) (ht : UnitTwist Z.ρ int.onAnchorZ)
    (hm : M.Sound) (hg : A.Pure (M.fiber W.zero).F)
    (h1 : ∀ x ∈ (M.fiber W.zero).F 1, (fun a => (mark v a : ℂ)) ⬝ᵥ x = 0)
    {C : GL (Option I) W.A} (hC : GeneralLinearGroup.map (W.eval W.zero) C = (M.P W.zero)⁻¹)
    (hc : ∃ᶠ N in atTop, SlotAt (variableScreen int C (mark v)) N)
    (hu : ∀ a, (M.onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ Gamma M.toArithmeticSystem (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v := by
  have he (a) : (rationalAction int.onAnchorZ a).val *ᵥ Pi.single none 1 = Pi.single none 1 := by
    rw [rationalAction,int.up_onAnchorZ]
    exact hu a
  have h := pair_fixed labels ho hz ht hg (slot_data int hm hC h1 hc) he trail
  change ∀ᶠ j in atTop, ∀ a ∈ arithmetic int.onAnchorZ (c j).pass,
    coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v at h
  simpa only [arithmetic_onAnchorZ] using h

end
section
open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open scoped BSD.Common.Analytic
attribute [local instance] arena_laws
variable {W H : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {p : ℕ} {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → H.A}
    (v : qFiber Y (2*(p:ℤ)) W.zero)
    (m : Marking W I (Cell.single (asSFT Y)) (2*(p:ℤ)))
    {X : Panel 2 W I}


def Checks (int : X.toArithmeticSystem.Integral) (p : ℕ)
    (w : I → ℤ) (C : GL (Option I) W.A) : Prop :=
  (∃ wt : Option I → ℤ, ∃ᶠ N in atTop, ∃ a lo hi, Window a lo hi ∧
    ∃ η, DoubleComparisonAt η (fun _ : Unit =>
      PanelScreen.screen (raised_integral (rowPanel_integral int p) p) wt) N Bool a lo hi) ∧
  (∃ᶠ N in atTop, SlotAt (variableScreen (rowPanel_integral int p) C (mark w)) N)

variable [HorizontalClosure]

include hd in
theorem fixed_on_trail {f : Pass H W} (hf : f.Pointed)
    (hm : m.DefinesRail X.toHodgeSystem)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    {w : I → ℤ} {a : ℚ} (ha : Clears (fun j => (geometricBasis m W.zero).repr v j) w a)
    {C : GL (Option I) H.A}
    (hC : GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P W.zero)⁻¹)
    (hc : Checks (X := X.pull f) (int.pull f) p w C)
    {σ : Type} [Fintype σ] {idx : σ → ι} {c : ℕ → Couple H g idx}
    {k : Stage} {γ α : ℝ} (tr : Trail c k γ α) :
    ∀ᶠ j in atTop, fixedQ hY v (f.comp (c j).pass) := by
  obtain ⟨B,hB⟩ := geometric_pure hY m hm hd
  obtain ⟨⟨wt,coarse⟩,fine⟩ := hc
  let T := X.pull f
  have hint : T.toArithmeticSystem.Integral := int.pull f
  have sound := rowPanel_sound (hx.pull f) p
  have hb : (T.fiber H.zero) = (X.fiber W.zero) := by
    change (X.fiber (f.lift H.zero)) = _
    rw [hf]
  have raised_top : ((raised (rowPanel T p) p).fiber H.zero).F 0 = ⊤ := by
    change ((raised (rowPanel X p) p).fiber (f.lift H.zero)).F 0 = ⊤
    rw [hf]
    exact raised_row_effective hY m hm
  have full := PanelScreen.screen_two (raised_integral (rowPanel_integral hint p) p) wt
    (raised_sound sound p) raised_top coarse
  have hp := rowPanel_pure (X := T) (p := p) (s := H.zero) (hb.symm ▸ hB)
  have hw := hodge_cleared ha (geometric_hodge hY m hm v hv)
  have kill := rowPanel_hodge (X := T) (s := H.zero) (p := p) (hb.symm ▸ hw)
  have hC' := hC.trans (congrArg Inv.inv (rowPanel_at_zero X p hf).symm)
  have fix := pair_gamma residue_labels pair_bound full
    (rowPanel_integral hint p) (raised_twist _ p) sound hp kill hC'
    fine (rowSystem_unit T.toArithmeticSystem p) tr
  filter_upwards [fix] with j hj
  apply fixedQ_of_gamma hY (geometric_columns hY m hm.toDefinesArithmeticTransport)
    (rowSystem_dual X.toArithmeticSystem p) ((geometricBasis m W.zero).sum_repr v) ha
  rw [PanelScreen.gamma_pass,rowSystem_pull]
  exact hj

end
open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open scoped BSD.Common.Analytic
attribute [local instance] arena_laws
def ArithmeticInput : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
  ∀ (H : Hall) (F : Pass H V) (C : GL (Option (Fin n)) H.A),
    F.Pointed → Function.Injective H.a →
    GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P V.zero)⁻¹ →
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧
      Checks (X := X.pull (F.comp g)) (int.pull (F.comp g)) p w
        (GeneralLinearGroup.map g.ψ C)

section
variable [CohomologyFiberLaws] [BettiMarkingLaws] [MarkedGeneratorLaws]

set_option maxHeartbeats 880000 in
theorem fixed_geometric_rows (conn : FilteredConnectionAgreement) (hc : ArithmeticInput) : FrameFixed := by
  let := HorizontalClosure.holds
  intro V Y hY d hd p fr v hv
  obtain ⟨n,m,b,X,hl,hm,hg,int,hi⟩ := lattice_panel hY fr
  have hx := conn (geometric_source Y hY).compatible hm
  obtain ⟨w,a,ha⟩ := clear_row (fun j => (geometricBasis m V.zero).repr v j)
  have hw := hodge_cleared ha (geometric_hodge hY m hm.toDefinesRail v hv)
  obtain ⟨H,F,C,hF,hj,hC⟩ := generic_matrix V ((rowPanel X p).P V.zero)⁻¹
  obtain ⟨D,g,hg',hD⟩ := hc V Y hY d hd p n m b X hl hm hg hx hi int w hw H F C hF hj hC
  have hC' : GeneralLinearGroup.map (D.eval D.zero) (GeneralLinearGroup.map g.ψ C) =
      ((rowPanel X p).P V.zero)⁻¹ := by
    rw [← hC]
    apply Units.ext
    change (C.val.map g.ψ).map (D.eval D.zero) = C.val.map (H.eval H.zero)
    rw [g.eval_matrix,hg']
  refine ⟨D,F.comp g,hF.comp hg',?_⟩
  intro ι _ α k idx c s γ β ht
  exact fixed_on_trail hY hd v m (hF.comp hg') hm.toDefinesRail hv hx int ha hC' hD ht

end
theorem suffices_for_absolute (h : ArithmeticInput) : JSP001047 := by
  let := CohomologyFiberLaws.holds
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  exact absolute_of_frames (fixed_geometric_rows FilteredConnectionAgreement.holds h)


#print axioms pair_bound
#print axioms of_positive
#print axioms suffices_for_absolute
#check suffices_for_absolute
end AbsoluteHodge.Bridge.RankTest
