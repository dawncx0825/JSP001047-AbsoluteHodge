module
public import Bridge.ScreenPPWind
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors

/-! Tangential marks are holomorphic in local analytic coordinates. The actual vertical family is a polarized period disk with the given monodromy. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Matrix Filter Topology MumfordTate.Spec IteratedPeriods.Monodromy

variable {W : Hall} {A : Cage W} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → W.Mark} {z : E → ℂ} {u : E}

theorem glass_atZ (T : A.TangentialMarking) (hx : Glass x u) (hz : AnalyticAt ℂ z u)
    (h : A.Good (x u) (z u)) : Glass (fun v => T.atZ (x v) (z v)) u := by
  have c : ContinuousAt (fun v => (x v,z v)) u := hx.cont.prodMk_nhds hz.continuousAt
  have good : ∀ᶠ v in 𝓝 u, A.Good (x v) (z v) :=
    c.eventually (A.isOpen_good.eventually_mem h)
  refine ⟨(T.continuous.continuousAt (A.isOpen_good.mem_nhds h)).comp c,?_⟩
  intro b
  let f (v : E) : A.B →+* ℂ := (A.W.loc (T.atZ (x v) (z v))).toRingHom
  refine family_poly_localize (Submonoid.powers A.divisor) f (fun g => AnalyticAt ℂ g u)
    (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.mul)
    (fun _ _ a d e => a.div d (e u)) (fun a => ?_) ?_ b
  · rw [← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
    apply (hx.hol a).congr
    filter_upwards [good] with v hv
    exact DFunLike.congr_fun (T.base _ _ hv).symm a
  · have hp : AnalyticAt ℂ q (z u) := differentiable_q.analyticAt _
    apply (hp.comp hz).congr
    filter_upwards [good] with v hv
    exact (T.w _ _ hv).symm

variable [Digit] {s : LineSource W} (T : s.C.TangentialMarking)

lemma flag_horizontal [FiniteDimensional ℂ E] (hx : Glass x u) (hz : AnalyticAt ℂ z u)
    (h : s.C.Good (x u) (z u)) :
    MumfordTate.H.VHS.Horizontal (fun v => T.flag s.V (x v) (z v)) u := by
  have g := glass_atZ T hx hz h
  exact s.h.horizontal _ _ g.cont g.hol

theorem halfPlane (x : W.Mark) (r : ℝ)
    (good : ∀ z : ℂ, r < z.im → s.C.Good x z) :
    IsPolarizedPeriodDisk s.h.polar.choose 0 (T.monC s.V) r (T.flag s.V x) where
  integral := ⟨(inertiaZ T).val,turn_change s.h.bettiIntegral _ _
    (T.loc_step (s.C.exists_good T.cusp W.zero).choose_spec)⟩
  isom := s.h.polar.choose_spec.isom _ _
    (T.loc_step (s.C.exists_good T.cusp W.zero).choose_spec)
  pure z _ := s.h.polar.choose_spec.anti _
  step z hz := by
    unfold Cage.TangentialMarking.monC
    rw [T.mon_shift _ (good z hz)]
    exact shift_flag s.h.horizontal _ _ _
  horizontal z hz := flag_horizontal T (x := fun _ => x) (z := id)
    ⟨continuousAt_const,fun _ => analyticAt_const⟩ analyticAt_id (good z hz)

end AbsoluteHodge.Bridge.Disk.LineSource
