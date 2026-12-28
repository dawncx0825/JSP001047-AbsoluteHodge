module
public import Bridge.OrbitRealShoreMotion

/-! For an étale sheet over an ordinary disk the Laurent ring homomorphism has no pole. Its zeroth coefficient is the value on the zero section. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open Analytic LaurentSeries Metric
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    {r : ℝ}

theorem expanded {f : ℂ → R →+* ℂ} (v : ∀ z, Sol (f z) A)
    (h : ∀ z ∈ ball (0:ℂ) r, ∀ i : R, AnalyticAt ℂ (fun t => f t i) z)
    (c : ContinuousOn (fun t => spot (v t).toRingHom) (ball (0:ℂ) r)) (hr : 0 < r) :
    ∃ g : A →+* ℂ⸨X⸩, ∀ a, ∀ z ∈ ball (0:ℂ) r, HasSumAt (g a) z (v z a) := by
  let d (t : ℂ) := spot (v t).toRingHom
  have hol (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HolAt d z := by
    apply ((Sol.holIsoAt_restrict R (d z)).holImmersionAt.regAt_comp_iff
      (c.continuousAt (isOpen_ball.mem_nhds hz))).mp
    refine Sol.regAt_iff.mpr (mem_of_superset (isOpen_ball.mem_nhds hz) (fun t ht i => ?_))
    apply holAt_iff.mpr
    exact (h t ht i).congr (Eventually.of_forall fun s => ((v s).commutes i).symm)
  have diff (a : A) : DifferentiableOn ℂ (fun z => v z a) (ball (0:ℂ) r) :=
    fun z hz => ((Sol.regAt_apply _ a).comp (hol z hz)).analyticAt.differentiableAt.differentiableWithinAt
  let u (a : A) : ℂ⸨X⸩ := taylorSeries 0 (fun z => v z a)
  have rep (a : A) : Represents (u a) r (fun z => v z a) := Represents.taylor (diff a)
  refine ⟨⟨⟨⟨u,?_⟩,?_⟩,?_,?_⟩,fun a z hz => ?_⟩
  · exact (rep _).unique (.congr .one (fun _ _ => (map_one _).symm)) hr
  · intro i j
    exact (rep _).unique (.congr ((rep i).mul (rep j)) (fun _ _ => (map_mul _ _ _).symm)) hr
  · exact (rep _).unique (.congr .zero (fun _ _ => (map_zero _).symm)) hr
  · intro i j
    exact (rep _).unique (.congr ((rep i).add (rep j)) (fun _ _ => (map_add _ _ _).symm)) hr
  · change HasSumAt (u a) z _
    dsimp only [u];rw [hasSumAt_coe]
    simpa using hasSum_taylorSeries (diff a) hz

end AbsoluteHodge.Bridge.Disk.Shore
