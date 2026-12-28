module
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import Bridge.ScreenCommon
import PeriodBridge.CutProof

/-! For a geometric generator the two filtration cutoffs follow directly from
the fiber comparison and the degree range of the defining cell. No analytic
regularity of the period frame is required for these two cutoffs. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PanelScreen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds Geo MarkedSystems GeometricFamilies
open AlgebraicGeometry Filter _root_.Topology

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
attribute [local instance] Geo.Comparison.assembled Geo.LogComparison.assembled

theorem geo_effective {p : ℕ} [Fact p.Prime] {Y : Panel p H n} (hg : Y.Geo) (x : H.Mark) :
    (Y.fiber x).F 0 = ⊤ := by
  obtain ⟨C,j,m,d,-,hm⟩ := hg
  let σ := H.eval x
  let t := RingHom.id ℂ
  have e : (Sp.map σ).pt (Sp.pt t) = H.seat (H.loc x) := hol_pt_comp rfl
  have r := (hm.mhs x t _ e (C.isCart_bc _)).2 0
  rw [r,Cell.F_eq_top _ _ _ le_rfl, Submodule.comap_top]

theorem geo_range {p : ℕ} [Fact p.Prime] {Y : Panel p H n} (hg : Y.Geo) :
    ∀ᶠ N : ℕ in atTop, ∀ x : H.Mark, (Y.fiber x).F (N+1) = ⊥ := by
  obtain ⟨C,j,m,d,-,hm⟩ := hg
  obtain ⟨M,hM⟩ := (Set.finite_range (fun a => j - C.deg a)).bddAbove
  refine (eventually_ge_atTop M.natAbs).mono ?_
  intro N hN x
  let σ := H.eval x
  let t := RingHom.id ℂ
  have e : (Sp.map σ).pt (Sp.pt t) = H.seat (H.loc x) := hol_pt_comp rfl
  have r := (hm.mhs x t _ e (C.isCart_bc _)).2
  obtain ⟨q,hq⟩ := (Y.fiber x).opposed.botF
  refine bot_unique ?_
  rw [← hq,r,r, Cell.F_eq_bot_of_lt _ _ _ ?_]
  · exact Submodule.comap_mono bot_le
  · intro a
    have hv : j - C.deg a ≤ M := hM (Set.mem_range_self a)
    change j - C.deg a < (N:ℤ) + 1
    omega

open ArithmeticOrbits SchwarzBounds ReturnBounds
attribute [local instance] binary
variable {Y : Panel 2 H n} (int : Y.toArithmeticSystem.Integral) (wt : n → ℤ)

theorem geo_fits (hg : Y.Geo) : ∀ᶠ N in atTop, (screen int wt).Fits N := by
  refine (geo_range hg).mono ?_
  intro N hN
  refine Eventually.of_forall fun x => ?_
  have anti := (Y.fiber x).opposed.antiF
  have fit : FlagInterpolation.Fits N (Y.fiber x).F :=
    ⟨anti, top_unique ((geo_effective hg x).ge.trans (anti (by omega))), hN x⟩
  exact ⟨fit,fit⟩

variable [Arena.Facts]

theorem geo_full (hg : Y.Geo) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (η : ℝ → ℝ) (cmp : ∀ᶠ N in atTop, FullAt u False η (fun _ : Unit => screen int wt) N) :
    FullComparisonData (screen int wt) :=
  ⟨int.continuous_onAnchorZ, geo_fits int wt hg, Eventually.of_forall fun x =>
    ⟨geo_effective hg x,rfl⟩, u,hu,η,cmp⟩

theorem geo_two (hg : Y.Geo)
    (cmp : ∃ᶠ N in atTop, ∃ a lo hi, Window a lo hi ∧
      ∃ η, DoubleComparisonAt η (fun _ : Unit => screen int wt) N Bool a lo hi) :
    TwoSidedComparisonData (screen int wt) :=
  ⟨int.continuous_onAnchorZ, geo_fits int wt hg, Eventually.of_forall fun x =>
    ⟨geo_effective hg x,rfl⟩, cmp⟩

theorem gamma_of_geo {σ ι : Type} [Fintype σ] [Fintype ι]
    {g : ι → H.A} {idx : σ → ι} {c : ℕ → Couple H g idx}
    {k : Stage} {γ α : ℝ} (trail : Trail c k γ α) (orb : TwoSidedOrbitBound)
    (hg : Y.Geo) (cmp : ∃ᶠ N in atTop, ∃ a lo hi, Window a lo hi ∧
      ∃ η, DoubleComparisonAt η (fun _ : Unit => screen int wt) N Bool a lo hi) :
    LinkedOrbitBounds k.k (fun i => Gamma Y.toArithmeticSystem (c i).pass) :=
  gamma_two trail orb int (screen int wt) (geo_two int wt hg cmp) rfl

end AbsoluteHodge.Bridge.PanelScreen
