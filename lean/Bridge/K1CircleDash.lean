module
public import Bridge.K1CircleCast
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.OrdinaryPatches
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.LiftBoundsProofs

/-! Uniform short-step control for all packet choices on the reference
circle. The Taylor cutoff is selected before the stage, cover and frame. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter Equiv
open scoped Alphabet Matrix.Norms.L2Operator

theorem packet_short : Jet.PacketShort :=
  Jet.PacketShort.of_prerequisites (Jet.PacketPlate.of_prerequisites
    Jet.StageLines.of_prerequisites) Lift.Short.holds

def ShortCut (C : ℕ) : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} [Finite I] {a : Hour V I} {m : Stage V},
    a.AdmissibleStage m → ∀ {R : ℝ}, R < m.size → ∀ {M : ℝ}, 0 < M →
    ∀ (j : V.J) (N : ℕ) (fr : Jet.Kit (V.f j).C ((V.f j).levels N)),
      Jet.Ready _ _ fr a.b true →
    ∃ H : ℝ, 0 < H ∧
      ∀ {i : I} (p : a.Choice i) {s : ℂ}, ‖s‖ ≤ R →
      ∀ {x y : (V.f j).P.Y} {r : ℝ}, Jet.Dash (V.f j).P M r (a.place p s) x y →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Perm X)
        (d : ℕ), ‖Jet.run a p j N fr ρ x y true d (C * d) - 1‖ ≤ H * Real.exp (-(d : ℝ))

theorem eventually_short_cut : ∀ᶠ C in atTop, ShortCut C := by
  filter_upwards [packet_short 1 one_pos] with C h
  intro inst V I fin a m ha R hr M hm j n fr ready
  obtain ⟨H,hH,run⟩ := h ha hr hm j n fr ready
  exact ⟨H,hH,fun p _ hs _ _ _ dash _ _ _ ρ d =>
    run p hs (by simp) dash true (by simp) ρ d⟩

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

lemma radius_dash {T : Type} [TopologicalSpace T] (P : MarkedLines T)
    {δ R M : ℝ} {b : T} {x y : P.Y} (hx : P.base x = b) (nx : ‖P.z x‖ ≤ R)
    (ny : ‖P.z y‖ ≤ R) (hR : 8 * R ≤ M) (hδ : M⁻¹ ≤ δ)
    (step : DirectedRadiusStep P.co δ x y) :
    Jet.Dash P M (4 * dist (P.z x) (P.z y)) b x y := by
  have hi := dist_le_norm_add_norm (P.z x) (P.z y)
  obtain ⟨f,cont,co,x0,y0⟩ := step
  have sub : ball (P.z y) (4 * dist (P.z x) (P.z y) + M⁻¹) ⊆
      ball (P.z y) (4 * dist (P.z x) (P.z y) + δ) :=
    ball_subset_ball (by linarith)
  subst b
  exact ⟨le_rfl,by linarith [norm_nonneg (P.z x)],by linarith,
    f,cont.mono sub,fun z h => co z (sub h),x0,y0⟩

lemma dash_budget (t : Tent V) :
    ∃ M : ℝ, 0 < M ∧
    ∀ {I : Type} {a : Hour V I} {i : I} {p : a.Choice i} {B : TestBlocks V}
      {u : t.Seat} {c : B.Cast p u}, OnCircle c → a.Acts p t.g → q u.z = t.g.c →
    ∀ (j : B.B) (k : B.rank j) (n : Fin (t.g.len (B.key j) k)),
      let x := c.node j k n.castSucc
      let y := c.node j k n.succ
      (∃ r, Jet.Dash (B.f j).P M r (a.place p u.s) x y) ∧
      ∃ r, Jet.Dash (B.f j).P M r (a.place p u.s) y x := by
  have bound : ∀ᶠ R : ℝ in atTop, ∀ j k n, ∀ x ∈ t.g.actor,
      ‖t.g.L.node j x.1 x.2.1 k n (x.2.2 j)‖ ≤ R := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun n => ?_
    have cont := t.g.L.continuous_node j k n (f := fun x => x.2.2 j) (by fun_prop)
    obtain ⟨r,hr⟩ := t.g.compact.exists_bound_of_continuousOn cont.continuousOn
    filter_upwards [eventually_ge_atTop r] with R le x hx
    exact (hr x hx).trans le
  obtain ⟨R,hR⟩ := bound.exists
  let M := max (8*R) (t.g.δ⁻¹)
  have pos : 0 < M := (inv_pos.mpr t.g.positive).trans_le (le_max_right ..)
  have small : M⁻¹ ≤ t.g.δ := (inv_le_comm₀ pos t.g.positive).mpr (le_max_right ..)
  refine ⟨M,pos,?_⟩
  intro I a i p B u c hc acts hz j k n
  have base (z) : (B.f j).P.base (c.node j k z) = a.place p u.s :=
    congrArg Prod.fst (c.at_node j k z)
  have low (z) : ‖(B.f j).P.z (c.node j k z)‖ ≤ R := by
    rw [MarkedLines.z,c.at_node,hz]
    exact hR (B.key j) k z _ (acts u.s u.gs)
  obtain ⟨f,g⟩ := circle_step hc j k n
  exact ⟨⟨_,radius_dash _ (base _) (low _) (low _) (le_max_left ..) small f⟩,
    ⟨_,radius_dash _ (base _) (low _) (low _) (le_max_left ..) small g⟩⟩

end AbsoluteHodge.Bridge.K1

