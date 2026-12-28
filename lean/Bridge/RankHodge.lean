module
public import Bridge.RankShell
public import Bridge.RankTarget
public import Bridge.OneTrail
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! A route through the pure Hodge comparison and a dyadic exclusion.
No auxiliary moving hyperplane or rational descent of the orbit span is
required by the depth argument. The exclusion at positive logarithmic
depth remains a geometric hypothesis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {I : Type} [DecidableEq I] [Fintype I]
    {Γ : ℕ → Subgroup (GL (Option I) ℚ_[2])} {k : Stage}

def Exclusion (Γ : ℕ → Subgroup (GL (Option I) ℚ_[2])) (k : Stage) (v : I → ℤ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ j in atTop,
    LevelFour (dualGroup (Γ j)) ∧ ∃ s : ℕ, (k.k j)^ε ≤ (2:ℝ)^s ∧
      ∀ g ∈ dualGroup (Γ j), ¬ AtDepth (coords ℚ_[2] v) g s

theorem price_of_index {d s : ℕ} (h : 0 < d) (le : (d:ℝ) ≤ (2:ℝ)^s) :
    padicValNat 2 d ≤ s := by
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  exact (Nat.le_of_dvd h pow_padicValNat_dvd).trans (by exact_mod_cast le)

theorem frequently_rows (v : I → ℤ) (unit : ∀ i, PreservesUnit (Γ i))
    (cert : MatrixCert atTop k.k (fun i => dualGroup (Γ i))) (ex : Exclusion Γ k v) :
    ∃ᶠ i in atTop, ∀ g ∈ Γ i, coords ℚ_[2] v ᵥ* g.val = coords ℚ_[2] v := by
  obtain ⟨ε,hε,h⟩ := ex
  have bound := marked_bounty k.grows cert v
  apply (h.and_eventually (bound.finite.and (bound.index ε hε))).mono
  rintro i ⟨⟨four,s,hs,avoid⟩,fin,low⟩ g hg
  rw [Real.norm_natCast] at low
  unfold integralVectorOrbit at low fin
  rw [coords_mark] at low fin
  have hv : ∀ j, ‖coords ℚ_[2] v j‖ ≤ 1 := by
    rw [← coords_mark]
    exact fun _ => Padic.norm_int_le_one _
  have hi := fixed_of_depth four hv (normalized_dual (unit i) v) fin
    (price_of_index fin (low.trans hs)) avoid
  have he := hi _ ⟨g⁻¹,(Γ i).inv_mem hg,rfl⟩
  change ((g⁻¹)⁻¹).valᵀ *ᵥ coords ℚ_[2] v = coords ℚ_[2] v at he
  rw [inv_inv] at he
  exact (show coords ℚ_[2] v ᵥ* g.val = g.valᵀ *ᵥ coords ℚ_[2] v from
    funext fun j => dotProduct_comm (coords ℚ_[2] v) (g.val.col j)).trans he

variable {V D : Hall} {X : Panel 2 V I} {p : ℕ}

def Coarse (int : X.toArithmeticSystem.Integral) (p : ℕ) : Prop :=
  ∃ wt : Option I → ℤ, ∃ᶠ N in atTop, ∃ a lo hi, SchwarzBounds.Window a lo hi ∧
    ∃ η, DoubleComparisonAt η (fun _ : Unit =>
      PanelScreen.screen (raised_integral (rowPanel_integral int p) p) wt) N Bool a lo hi

theorem depth_rows [HorizontalClosure]
    {Y : QP V.A} (hY : Y.Proj)
    (m : Marking V I (Cell.single (asSFT Y)) (2*(p:ℤ))) (hm : m.DefinesRail X.toHodgeSystem)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    {f : Pass D V} (hf : f.Pointed)
    {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → D.A} {idx : σ → ι}
    {c : ℕ → Couple D g idx} {γ α : ℝ} (tr : Trail c k γ α)
    (coarse : Coarse (X := X.pull f) (int.pull f) p)
    {w : I → ℤ} (ex : Exclusion
      (fun j => Gamma (rowSystem X.toArithmeticSystem p) (f.comp (c j).pass)) k w) :
    ∃ᶠ j in atTop, ∀ a ∈ Gamma (rowSystem X.toArithmeticSystem p) (f.comp (c j).pass),
      coords ℚ_[2] w ᵥ* a.val = coords ℚ_[2] w := by
  obtain ⟨wt,hcoarse⟩ := coarse
  let T := X.pull f
  have hint : T.toArithmeticSystem.Integral := int.pull f
  have top : ((raised (rowPanel T p) p).fiber D.zero).F 0 = ⊤ := by
    change ((raised (rowPanel X p) p).fiber (f.lift D.zero)).F 0 = ⊤
    rw [hf]
    exact raised_row_effective hY m hm
  have sound := rowPanel_sound (hx.pull f) p
  let r := rowPanel_integral hint p
  have test := PanelScreen.screen_two (raised_integral r p) wt
    (raised_sound sound p) top hcoarse
  have h := pair_bound _ test (fun j => coarse_slip (c j).toPair) k.k (slow_coarse tr)
  have cert : MatrixCert atTop k.k (fun i => dualGroup (arithmetic r.onAnchorZ (c i).pass)) :=
    h.linked _ (fun _ => dual_integral (integral_arithmetic _ _))
      (dual_twist_link (raised_twist r p) (fun n => (c n).Z) (fun n => (c n).pass))
  have hu (i) : PreservesUnit (arithmetic r.onAnchorZ (c i).pass) := by
    apply arithmetic_unit
    intro a
    rw [rationalAction,r.up_onAnchorZ]
    exact rowSystem_unit _ _ _
  simp only [PanelScreen.gamma_pass,rowSystem_pull] at ex ⊢
  simp only [arithmetic_onAnchorZ] at cert hu
  exact frequently_rows w hu cert ex

def HodgeTests : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
    ∀ r : V.A, Transcendental ℚ (V.a r) →
    ∃ (D : Hall) (f : Pass D V), f.Pointed ∧ Coarse (X := X.pull f) (int.pull f) p ∧
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → D.A) (a : ℕ) (idx : Fin (a+1) → ι),
    g (idx 0) = f.ψ r ∧
    ∃ (c : ℕ → Couple D g idx) (k : Stage) (γ α : ℝ), Trail c k γ α ∧
      Exclusion (fun j => Gamma (rowSystem X.toArithmeticSystem p) (f.comp (c j).pass)) k w

theorem absolute_of_hodge_tests (h : HodgeTests) : JSP001047 := by
  let := CohomologyFiberLaws.holds
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := HorizontalClosure.holds
  apply Probe.oneTrail_suffices
  intro V Y hY d hd p fr v hv r hr
  obtain ⟨n,m,b,X,hl,hm,hg,int,hi⟩ := lattice_panel hY fr
  have hx := FilteredConnectionAgreement.holds (geometric_source Y hY).compatible hm
  obtain ⟨w,a,ha⟩ := clear_row (fun j => (geometricBasis m V.zero).repr v j)
  have hw := hodge_cleared ha (geometric_hodge hY m hm.toDefinesRail v hv)
  obtain ⟨D,f,hf,coarse,ι,i,g,t,idx,e,c,k,γ,α,tr,ex⟩ :=
    h V Y hY d hd p n m b X hl hm hg hx hi int w hw r hr
  refine ⟨D,f,hf,ι,i,g,t,idx,e,c,k,γ,α,tr,?_⟩
  apply (depth_rows hY m hm.toDefinesRail hx int hf tr coarse ex).mono
  intro j hj
  exact fixedQ_of_gamma hY (geometric_columns hY m hm.toDefinesArithmeticTransport)
    (rowSystem_dual X.toArithmeticSystem p) ((geometricBasis m V.zero).sum_repr v) ha hj

#print axioms absolute_of_hodge_tests
#check absolute_of_hodge_tests
end AbsoluteHodge.Bridge.RankTest
