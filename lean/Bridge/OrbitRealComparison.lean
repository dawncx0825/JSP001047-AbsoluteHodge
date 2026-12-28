module
public import Bridge.OrbitRealEffective
public import Bridge.OrbitArithmetic

/-! For the two period bounds, specialize both displays to explicitly
constructed panels. No auxiliary representation or pairing is needed. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Filter
open OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds PeriodBounds.GeometricFamilies
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {p : ℕ} {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → W.A}
    (v : qFiber Y (2*(p:ℤ)) W.zero)
    (m : Marking W I (Cell.single (asSFT Y)) (2*(p:ℤ)))
    {X : Panel 2 W I}

include hY in
theorem raised_row_effective (hm : m.DefinesRail X.toHodgeSystem) :
    ((raised (rowPanel X p) p).fiber W.zero).F 0 = ⊤ := by
  let s := markEval W W.zero
  let b : Module.Basis I ℚ ((Cell.single (asSFT Y)).HB (Sp.pt s) ℚ (2*(p:ℤ))) := m.b W.zero
  have hf : FitsMHS (Sp.pt s) b (X.fiber W.zero) := hm.mhs W.zero
  apply raised_effective
  refine eq_top_iff.mpr (fun x _ => (rowPanel_steps X p W.zero _ x).mpr ⟨by omega,?_⟩)
  apply mem_dotPerp.mpr
  intro y hy
  change y ∈ (X.fiber W.zero).F ((p:ℤ) + (1 - -p)) at hy
  rw [analyticBasis_flag Y s (2*(p:ℤ)) b hY hf,Submodule.mem_map_equiv] at hy
  have e : y = 0 := by
    let T := (analyticBasis Y s (2*(p:ℤ)) b).equivFun
    apply T.symm.injective
    rw [map_zero]
    exact Subtype.ext ((Y.MH_bounds s).f_bot
      (show 2*(p:ℤ) < (p:ℤ) + (1 - -p) by omega) (DG.mem_slice.mp (T.symm y).property) hy)
  rw [e,dotProduct_zero]

def BothDisplays (int : X.toArithmeticSystem.Integral) (p : ℕ) (w : I → ℤ) : Prop :=
  (∃ (u : Ultrafilter ℕ) (η : ℝ → ℝ) (wt : Option I → ℤ), (u : Filter ℕ) ≤ atTop ∧
    ∀ᶠ N in atTop, FullAt u False η (fun _ : Unit =>
      PanelScreen.screen (raised_integral (rowPanel_integral int p) p) wt) N) ∧
  (∃ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop ∧
    ∃ᶠ N in atTop, FullAt u False PP.floor (fun _ : Unit =>
      markedScreen (rowPanel_integral int p) (mark w)) N)

variable [HorizontalClosure]
include hd in
theorem trailFixedQ_of_displays
    (hm : m.DefinesRail X.toHodgeSystem)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    {w : I → ℤ} {a : ℚ} (ha : Clears (fun j => (geometricBasis m W.zero).repr v j) w a)
    (hc : BothDisplays int p w) : trailFixedQ hY v g := by
  obtain ⟨B,hB⟩ := geometric_pure hY m hm hd
  obtain ⟨⟨u,η,wt,hu,coarse⟩,⟨z,hz,fine⟩⟩ := hc
  have full := PanelScreen.screen_full (raised_integral (rowPanel_integral int p) p) wt
    (raised_sound (rowPanel_sound hx p) p) (raised_row_effective hY m hm) u hu η coarse
  exact trailFixedQ_of_one_row hY (geometric_columns hY m hm.toDefinesArithmeticTransport)
    ((geometricBasis m W.zero).sum_repr v) ha residue_labels orbit_bound full
    (rowPanel_integral int p) (raised_twist _ p) (rowPanel_sound hx p)
    (rowPanel_pure (X := X) (p := p) (s := W.zero) hB)
    (rowPanel_hodge (X := X) (s := W.zero) (p := p)
      (hodge_cleared ha (geometric_hodge hY m hm v hv)))
    (fine.mono fun _ hn => positive_floor hz hn) (rowPanel_system X p)

end AbsoluteHodge.Bridge.Disk
