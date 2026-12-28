module
public import Bridge.OrbitRealComparison
public import Bridge.ScreenVariable

/-! After adjoining the comparison matrix and making a common base change,
use the two displays on this base. The resulting invariant refers to the
original rational class along the projected trail. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Filter
open OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds PeriodBounds.GeometricFamilies
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws

variable {W H : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {p : ℕ} {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → H.A}
    (v : qFiber Y (2*(p:ℤ)) W.zero)
    (m : Marking W I (Cell.single (asSFT Y)) (2*(p:ℤ)))
    {X : Panel 2 W I}

theorem rowSystem_pull (T : ArithmeticSystem 2 W I) (p : ℤ) (f : Pass H W) :
    (rowSystem T p).pull f = rowSystem (T.pull f) p := by
  let e := rowNumbers I
  have ren (A : ArithmeticSystem 2 W (Unit ⊕ (I × Unit))) :
      (renumber A e).pull f = renumber (A.pull f) e := rfl
  unfold rowSystem
  rw [ren]
  simp [e]

theorem rowPanel_at_zero (X : Panel 2 W I) (p : ℤ) {f : Pass H W} (hf : f.Pointed) :
    (rowPanel (X.pull f) p).P H.zero = (rowPanel X p).P W.zero := by
  change (rowPanel X p).P (f.lift H.zero) = _
  rw [hf]

def VariableDisplays (int : X.toArithmeticSystem.Integral) (p : ℕ)
    (w : I → ℤ) (C : GL (Option I) W.A) : Prop :=
  (∃ (u : Ultrafilter ℕ) (η : ℝ → ℝ) (wt : Option I → ℤ), (u : Filter ℕ) ≤ atTop ∧
    ∀ᶠ N in atTop, FullAt u False η (fun _ : Unit =>
      PanelScreen.screen (raised_integral (rowPanel_integral int p) p) wt) N) ∧
  (∃ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop ∧
    ∃ᶠ N in atTop, FullAt u False PP.floor (fun _ : Unit =>
      variableScreen (rowPanel_integral int p) C (mark w)) N)

variable [HorizontalClosure]

include hd in
theorem fixedQ_after_pass {f : Pass H W} (hf : f.Pointed)
    (hm : m.DefinesRail X.toHodgeSystem)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    {w : I → ℤ} {a : ℚ} (ha : Clears (fun j => (geometricBasis m W.zero).repr v j) w a)
    {C : GL (Option I) H.A}
    (hC : GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P W.zero)⁻¹)
    (hc : VariableDisplays (X := X.pull f) (int.pull f) p w C)
    {σ : Type} [Fintype σ] {idx : σ → ι} {c : ℕ → Couple H g idx}
    {k : Stage} {γ α : ℝ} (tr : Trail c k γ α) :
    ∀ᶠ j in atTop, fixedQ hY v (f.comp (c j).pass) := by
  obtain ⟨B,hB⟩ := geometric_pure hY m hm hd
  obtain ⟨⟨u,η,wt,hu,coarse⟩,⟨z,hz,fine⟩⟩ := hc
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
  have full := PanelScreen.screen_full (raised_integral (rowPanel_integral hint p) p) wt
    (raised_sound sound p) raised_top u hu η coarse
  have hp := rowPanel_pure (X := T) (p := p) (s := H.zero) (hb.symm ▸ hB)
  have hw := hodge_cleared ha (geometric_hodge hY m hm v hv)
  have kill := rowPanel_hodge (X := T) (s := H.zero) (p := p) (hb.symm ▸ hw)
  have hC' := hC.trans (congrArg Inv.inv (rowPanel_at_zero X p hf).symm)
  have fix := fixed_variable_gamma impossible residue_labels orbit_bound full
    (rowPanel_integral hint p) (raised_twist _ p) sound hp kill hC'
    (fine.mono fun _ hn => positive_floor hz hn) (rowSystem_unit T.toArithmeticSystem p) tr
  filter_upwards [fix] with j hj
  apply fixedQ_of_gamma hY (geometric_columns hY m hm.toDefinesArithmeticTransport)
    (rowSystem_dual X.toArithmeticSystem p) ((geometricBasis m W.zero).sum_repr v) ha
  rw [PanelScreen.gamma_pass,rowSystem_pull]
  exact hj

end AbsoluteHodge.Bridge.Disk
