module
public import Bridge.OrbitRealShoreTaylor

/-! Taylor-expand the normalized solution on each root disk with the entire radius allowed by the punctures. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (e : ℕ+)
    (B : FiniteEtale.{0} C.W.A)
local notation "R" => Tab.R (rootChart T e)
local notation "L" => Tab.L (rootChart T e)
local notation "K" => Tab.Cap (rootChart T e) (enter T e) B
local notation "F" => Tab.Pull (rootChart T e) (enter T e) B
open LaurentSeries Metric
local notation "rad" => fun s => rootRad (Cage.r C (Hall.loc H s)) e

def clamp (s : H.Mark) (z : ℂ) : rootBall C e :=
  if h : ‖z‖ < rad s then ⟨(s,z),h⟩ else rootZero T e s

theorem clamp_eq (s : H.Mark) {z : ℂ} (h : ‖z‖ < rad s) :
    clamp T e s z = ⟨(s,z),h⟩ := dite_eq_left h

theorem clamp_cont (s : H.Mark) :
    ContinuousOn (clamp T e s) (ball 0 (rad s)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f (x : ball (0:ℂ) (rad s)) : rootBall C e :=
    ⟨(s,x.val),mem_ball_zero_iff.mp x.property⟩
  have h : Continuous f := by unfold f;fun_prop
  exact h.congr fun x => (clamp_eq T e s (mem_ball_zero_iff.mp x.property)).symm

theorem open_analytic (s : H.Mark) {z : ℂ} (hz : z ∈ ball (0:ℂ) (rad s)) (i : R) :
    AnalyticAt ℂ (fun t => openPt T e (clamp T e s t) i) z := by
  refine family_poly_localize (Submonoid.powers (rootChart T e).d)
    (fun t => openPt T e (clamp T e s t)) (fun f => AnalyticAt ℂ f z)
    (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.mul)
    (fun _ _ a b n => a.div b (n z)) (fun b => ?_) ?_ i
  · rw [← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
    apply (analyticAt_const (v := H.loc s b)).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    rw [clamp_eq T e s (mem_ball_zero_iff.mp ht),openPt,Tab.ptHom_base]
    rfl
  · change AnalyticAt ℂ (fun t => openPt T e (clamp T e s t) (rootChart T e).w) z
    apply analyticAt_id.congr
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    rw [clamp_eq T e s (mem_ball_zero_iff.mp ht),openPt,Tab.ptHom_w]
    rfl

def TracksSheet (s : H.Mark) (a : Sheets (openPt T e) K) (g : K →+* ℂ⸨X⸩) : Prop :=
  ∀ z : ℂ, ∀ h : ‖z‖ < rad s, ∀ i : K, HasSumAt (g i) z (a.val ⟨(s,z),h⟩ i)

theorem sheet_series (heal : (rootChart T e).Healed (enter T e) B)
    (s : H.Mark) (a : Sheets (openPt T e) K) :
    ∃ g : K →+* ℂ⸨X⸩, TracksSheet T e B s a g := by
  have := heal.etale
  have h : Continuous (fun t => spot (a.val t).toRingHom) :=
    (Sol.continuous_iff _).mpr a.cont
  obtain ⟨g,hg⟩ := expanded (fun t => a.val (clamp T e s t))
    (fun _ hz => open_analytic T e s hz) (h.comp_continuousOn (clamp_cont T e s))
    (rootRad_pos (C.r_pos T.cusp _) e)
  refine ⟨g,fun z h i => ?_⟩
  have k := hg i z (mem_ball_zero_iff.mpr h)
  rw [clamp_eq T e s h] at k
  exact k

end AbsoluteHodge.Bridge.Disk.Shore
