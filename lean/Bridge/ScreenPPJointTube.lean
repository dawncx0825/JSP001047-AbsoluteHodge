module
public import Bridge.ScreenPPCorner
public import Bridge.ScreenPPRay
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy

/-! Only the cusp has nontrivial monodromy. Apply the multivariable nilpotent orbit theorem to obtain an analytic matrix for the joint untwisting. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy
open scoped Matrix.Norms.Operator

variable [Digit] {W : Hall} {s : LineSource W} (a : CornerChart s.C) (T : s.C.TangentialMarking)

abbrev Slots {A : Cage W} (a : CornerChart A) := Option (Option (Fin a.n))

def logs (j : a.Slots) : Mat s.I := j.elim (logarithm (T.monC s.V)) (fun _ => 0)

def sheet (v : a.Slots → ℂ) := T.flag s.V (a.point (base v)) (v none + a.r * Complex.I)

lemma vert (v : Fin a.n → ℂ) (hv : ‖v‖ < 2) :
    IsPolarizedPeriodDisk s.h.polar.choose 0 (T.monC s.V) a.r (T.flag s.V (a.point v)) :=
  halfPlane T _ _ (a.available v hv)

theorem logTube (hu : IsNilpotent (T.monC s.V - 1)) :
    ∃ F, s.h.polar.choose.LogTube (a.logs T) (a.sheet T) F := by
  have hp := a.vert T 0 (by simp)
  have h₁ : IsUnipotentCover (T.monC s.V) 1 := ⟨one_pos,by rw [pow_one]; exact hu⟩
  have he : NormedSpace.exp (logarithm (T.monC s.V)) = T.monC s.V := by
    simpa using h₁.exp_logarithm
  have log : s.h.polar.choose.Logs (a.logs T) := by
    constructor
    · rintro (_|i)
      · exact logarithm_nil _
      · exact IsNilpotent.zero
    · rintro (_|i) (_|j) <;> simp [logs,Commute,SemiconjBy]
    · rintro (_|i)
      · exact hp.isSkew_logarithm
      · simp [logs,Skew]
  have x : s.h.polar.choose.Tube (fun i => NormedSpace.exp (a.logs T i)) (a.sheet T) := by
    constructor
    · rintro (_|i)
      · change s.h.polar.choose.Isom (NormedSpace.exp (logarithm (T.monC s.V)))
        rw [he]; exact hp.isom
      · simp [logs,Isom]
    · rintro (_|i) (_|j) <;> simp [logs,Commute,SemiconjBy]
    · exact fun _ _ => (s.h.polar.choose_spec.anti _).1
    · intro v hv
      have b := base_small hv
      have hz : AnalyticAt ℂ (fun v : a.Slots → ℂ => v none + a.r * Complex.I) v :=
        ((ContinuousLinearMap.proj none : (a.Slots → ℂ) →L[ℂ] ℂ).analyticAt v).add analyticAt_const
      exact flag_horizontal T ((a.hol _ b).comp (f := base) (base_hol v)) hz
        (a.available _ b _ (by simpa using hv none))
    · intro v hv
      rintro (_|i)
      · simp only [sheet,base_periodic,Pi.add_apply,Pi.single_eq_same,logs,Option.elim_none,he,
          add_right_comm (v none) 1]
        exact (a.vert T _ (base_small hv)).step _ (by simpa using hv none)
      · simp [sheet,base_periodic,logs,push_one]
  obtain ⟨F,v⟩ := Pairing.variation x.pos x.horiz
  exact ⟨F,log,x,v⟩

theorem joint (hu : IsNilpotent (T.monC s.V - 1)) :
    ∃ (F : Filtration s.I) (u : (a.Slots → ℂ) → Mat s.I),
      AnalyticAt ℂ u 0 ∧ IsUnit (u 0) ∧
      ∀ᶠ z in deep a.Slots, a.sheet T z =
        push (NormedSpace.exp (z none • logarithm (T.monC s.V)) * u (qexp z)) F := by
  obtain ⟨F,d⟩ := a.logTube T hu
  obtain ⟨u,h⟩ := d.exists_ext
  refine ⟨F,u,h.hol,h.unit,?_⟩
  filter_upwards [h.eqn] with z hz
  have e : pencil (a.logs T) z = z none • logarithm (T.monC s.V) := by
    simp [pencil,Fintype.sum_option,logs]
  rw [← e,push_mul,← hz]
  exact (LogTube.retwist _ _ _).symm

end AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
