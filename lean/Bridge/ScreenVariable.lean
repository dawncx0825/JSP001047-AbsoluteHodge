module
public import Bridge.OrbitAssemblePanel

/-! The one-step de Rham flag is carried by an algebraic matrix on the enlarged
base. At the marked point the comparison cancels it. Its two adjacent steps
give Griffiths transversality, and its motion is analytic on every chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open scoped Topology
open Matrix Filter Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 W n}

def variableScreen (int : Y.toArithmeticSystem.Integral) (C : GL n W.A)
    (e : n → ℤ) : Screen W n where
  wt := 0
  F s := FlagInterpolation.push ((Y.P s) * GeneralLinearGroup.map (W.eval s) C).val (active e)
  G s := (Y.fiber s).F
  ρ := int.onAnchorZ

theorem variable_flag (int : Y.toArithmeticSystem.Integral) (C : GL n W.A)
    (e : n → ℤ) (s : W.Mark) :
    (variableScreen int C e).F s =
      FlagInterpolation.push (Y.P s).val
        (FlagInterpolation.push (GeneralLinearGroup.map (W.eval s) C).val (active e)) :=
  FlagInterpolation.push_mul ..

theorem variable_at_zero (int : Y.toArithmeticSystem.Integral) {C : GL n W.A}
    (hC : GeneralLinearGroup.map (W.eval W.zero) C = (Y.P W.zero)⁻¹) (e : n → ℤ) :
    (variableScreen int C e).F W.zero = active e := by
  change FlagInterpolation.push ((Y.P W.zero) * GeneralLinearGroup.map (W.eval W.zero) C).val
    (active e) = _
  rw [hC,mul_inv_cancel,Units.val_one,FlagInterpolation.push_one]

theorem variable_fits (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) (C : GL n W.A)
    (e : n → ℤ) : ∀ᶠ N in atTop, (variableScreen int C e).Fits N := by
  filter_upwards [PanelScreen.screen_fits int 0 hy,eventually_ge_atTop 1] with N hn hN
  filter_upwards [hn] with s hs
  have h0 : Fits N (active e) := (step_fits _).mono hN
  exact ⟨h0.push ((Y.P s) * GeneralLinearGroup.map (W.eval s) C).isUnit,hs.2⟩

theorem variable_moves (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) (C : GL n W.A)
    (e : n → ℤ) : Moves (variableScreen int C e).F := by
  intro m g x hg _
  let A (z) := Y.P (g z) * GeneralLinearGroup.map (W.eval (g z)) C
  refine motion_of_chart (C := fun z => (A z).val) (A x).isUnit ?_
    (G := active e) (Eventually.of_forall fun _ => rfl)
  intro i j
  change AnalyticAt ℂ (fun z => ((Y.P (g z)).val * C.val.map (W.eval (g z))) i j) x
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _ =>
    ((hy.analyticAt hg).op_apply i k).fun_mul (hg.hol (C.val k j)))

theorem variable_griff (int : Y.toArithmeticSystem.Integral) (C : GL n W.A) (e : n → ℤ)
    (g : Plot W) (i : ℤ) (v : ℂ → n → ℂ) (v' : n → ℂ)
    (hv : HasDerivAt v v' 0)
    (h : ∀ᶠ z in 𝓝 0, v z ∈ (variableScreen int C e).F (g.pt z) i) :
    v' ∈ (variableScreen int C e).F (g.pt 0) (i - 1) := by
  by_cases hi : i ≤ 1
  · let A := Y.P (g.pt 0) * GeneralLinearGroup.map (W.eval (g.pt 0)) C
    exact Submodule.mem_map.mpr ⟨A⁻¹.val *ᵥ v',by simp [active,step,show i-1 ≤ 0 by omega],
      by change A.val *ᵥ (A⁻¹.val *ᵥ v') = v'
         rw [mulVec_mulVec,Units.mul_inv,one_mulVec]⟩
  have h0 : v =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [h] with z hz
    simpa [variableScreen,FlagInterpolation.push,active,step,show ¬ i ≤ 0 by omega,
      show i ≠ 1 by omega] using hz
  have eq := hv.unique ((hasDerivAt_const (0:ℂ) (0:n → ℂ)).congr_of_eventuallyEq h0)
  rw [eq]
  exact Submodule.zero_mem _

theorem pull_inverse {H : Hall} {f : Pass H W} (hf : f.Pointed) {C : GL n W.A}
    (hC : GeneralLinearGroup.map (W.eval W.zero) C = (Y.P W.zero)⁻¹) :
    GeneralLinearGroup.map (H.eval H.zero) (GeneralLinearGroup.map f.ψ C) =
      ((Y.pull f).P H.zero)⁻¹ := by
  have e : GeneralLinearGroup.map (H.eval H.zero) (GeneralLinearGroup.map f.ψ C) =
      GeneralLinearGroup.map (W.eval (f.lift H.zero)) C :=
    Units.ext (f.eval_matrix C.val _)
  rw [e,Y.pull_P,hf,hC]

theorem variable_pull {H : Hall} (f : Pass H W) (int : Y.toArithmeticSystem.Integral)
    (C : GL n W.A) (e : n → ℤ) (s : H.Mark) :
    (variableScreen (Y := Y.pull f) (int.pull f) (GeneralLinearGroup.map f.ψ C) e).F s =
      (variableScreen int C e).F (f.lift s) := by
  change FlagInterpolation.push ((Y.P (f.lift s)).val * ((C.val.map f.ψ).map (H.eval s))) (active e) = _
  rw [f.eval_matrix]
  rfl

variable [Arena.Facts]

theorem variable_data (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) {e : n → ℤ}
    {C : GL n W.A} (hC : GeneralLinearGroup.map (W.eval W.zero) C = (Y.P W.zero)⁻¹)
    (h1 : ∀ x ∈ (Y.fiber W.zero).F 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (hc : ∃ᶠ N in atTop, PositiveAt (variableScreen int C e) N) :
    MarkedData (variableScreen int C e) e (Y.fiber W.zero).F :=
  ⟨int.continuous_onAnchorZ,rfl,variable_at_zero int hC e,rfl,variable_moves int hy C e,
    Moves.hodge hy,h1,(hc.and_eventually (variable_fits int hy C e)).mono fun _ h => h.symm⟩

variable {σ ι I : Type} [Fintype σ] [Fintype ι] [Fintype I] [DecidableEq I] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {M : Panel 2 W (Option I)} {A : Pairing (Option I)} {v : I → ℤ}
    {Z : Screen W (Option I)}

theorem fixed_variable_gamma (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (ho : FullOrbitBound) (hz : FullComparisonData Z)
    (int : M.toArithmeticSystem.Integral) (ht : UnitTwist Z.ρ int.onAnchorZ)
    (hm : M.Sound) (hg : A.Pure (M.fiber W.zero).F)
    (h1 : ∀ x ∈ (M.fiber W.zero).F 1, (fun a => (mark v a : ℂ)) ⬝ᵥ x = 0)
    {C : GL (Option I) W.A} (hC : GeneralLinearGroup.map (W.eval W.zero) C = (M.P W.zero)⁻¹)
    (hc : ∃ᶠ N in atTop, PositiveAt (variableScreen int C (mark v)) N)
    (hu : ∀ a, (M.onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ Gamma M.toArithmeticSystem (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v := by
  have he (a) : (rationalAction int.onAnchorZ a).val *ᵥ Pi.single none 1 = Pi.single none 1 := by
    rw [rationalAction,int.up_onAnchorZ]
    exact hu a
  have h := fixed_trail imp labels ho hz ht hg (variable_data int hm hC h1 hc) he trail
  change ∀ᶠ j in atTop, ∀ a ∈ arithmetic int.onAnchorZ (c j).pass,
    coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v at h
  simpa only [arithmetic_onAnchorZ] using h

end AbsoluteHodge.Bridge.OrbitFrame
