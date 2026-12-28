module
public import Bridge.GermScalar
public import OAI.NumberTheory.Transcendence.Geo.Log.Hol

/-! Multivariable analytic chain rule in the smooth differential graded
algebra of germs. The coefficients are the complex partial derivatives. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence.Analytic
open Filter Topology
open HolRing (pd)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  {ι : Type} [Fintype ι] {C : Scene X} {x : X}
  {u : X → ι → ℂ} {p : (ι → ℂ) → ℂ}

theorem dv_analytic (hu : C.HolAt (Salon (ι → ℂ)) u x) (hp : AnalyticAt ℂ p (u x)) :
    C.dv (fun y => p (u y)) x =
      ∑ i, pd i p (u x) • C.dv (fun y => u y i) x := by
  have hs : C.SmoothAt (Room (ι → ℂ)) u x := hu.smooth
  have ht : (Room (ι → ℂ)).SmoothAt (Room ℂ) p (u x) :=
    (Scene.holAt_salon_iff.mpr hp).smooth
  rw [hs.dv_chain ht, hp.differentiableAt.fderiv_restrictScalars ℝ]
  apply LinearMap.ext
  intro v
  change fderiv ℂ p (u x) (C.dv u x v) = _
  rw [HolRing.fderiv_eq_sum_pd, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (pd i p (u x) * ·) (hs.dv_apply i v).symm

theorem df_analytic (hu : C.HolAt (Salon (ι → ℂ)) u x) (hp : AnalyticAt ℂ p (u x)) :
    C.df (fun y => p (u y)) x =
      (∑ i, C.fn (fun y => pd i p (u y)) * C.df (fun y => u y i)) x := by
  have h := hu.trans (Scene.holAt_salon_iff.mpr hp)
  rw [h.smooth.df_apply, dv_analytic hu hp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, C.fn_mul]
  change _ = pd i p (u x) • C.df (fun y => u y i) x
  rw [(hu.apply i).smooth.df_apply]

theorem germ_analytic (hu : C.HolAt (Salon (ι → ℂ)) u x) (hp : AnalyticAt ℂ p (u x)) :
    (C.deRham.stalk x).d (C.germ x (C.fn (fun y => p (u y)))) =
      ∑ i, C.deRhamCup x (C.germ x (C.fn (fun y => pd i p (u y))))
        ((C.deRham.stalk x).d (C.germ x (C.fn (fun y => u y i)))) := by
  have h := hu.trans (Scene.holAt_salon_iff.mpr hp)
  have hpd i := hu.trans (Scene.holAt_salon_iff.mpr (HolRing.analyticAt_pd hp i))
  have eq : C.Agree x (C.df (fun y => p (u y)))
      (∑ i, C.fn (fun y => pd i p (u y)) * C.df (fun y => u y i)) := by
    filter_upwards [hu.eventually, hu.smooth.continuousAt.tendsto.eventually
      hp.eventually_analyticAt] with y hy he
    exact df_analytic hy he
  rw [C.d_germ h.smooth.good_fn, C.d_fn, eq.germ]
  refine (C.pre.germ_sum (s := Finset.univ)
    (f := fun i => C.fn (fun y => pd i p (u y)) * C.df (fun y => u y i))
    (x := x) (fun i _ => (hpd i).smooth.good_fn.mul (hu.apply i).smooth.good_df)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.d_germ (hu.apply i).smooth.good_fn, C.d_fn,
    C.deRhamCup_germ (hpd i).smooth.good_fn (hu.apply i).smooth.good_df]

variable (C) (e : X ≃ₜ Y)
  (h : ∀ x (u : Y → ℂ), HolAt u (e x) → C.HolAt (Salon ℂ) (u ∘ e) x)
  (x)

theorem scalarGerm_op (v : ι → HolOs (e x)) (hp : AnalyticAt ℂ p (HolRing.value ∘ v)) :
    scalarGerm C e x (HolRing.op p v) =
      C.germ x (C.fn (fun y => p (fun i => (v i).rep (e y)))) :=
  (C.agree_fn.mpr ((HolOs.rep_op v p hp).comp_tendsto (e.continuous.tendsto x))).germ

set_option maxHeartbeats 500000 in
include h in
theorem scalarGerm_chain (v : ι → HolOs (e x)) (hp : AnalyticAt ℂ p (HolRing.value ∘ v)) :
    (C.deRham.stalk x).d (scalarGerm C e x (HolRing.op p v)) =
      ∑ i, C.deRhamCup x (scalarGerm C e x (HolRing.op (pd i p) v))
        ((C.deRham.stalk x).d (scalarGerm C e x (v i))) := by
  let u := fun y i => (v i).rep (e y)
  have hu : C.HolAt (Salon (ι → ℂ)) u x :=
    Scene.HolAt.pi (fun i => h x _ (v i).holAt_rep)
  have he : AnalyticAt ℂ p (u x) := by
    simpa only [u, HolOs.rep_self, Function.comp_def] using hp
  rw [scalarGerm_op C x e v hp, germ_analytic hu he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalarGerm_op C x e v (HolRing.analyticAt_pd hp i)]
  rfl

end AbsoluteHodge.Bridge.SmoothPeriod
