module
public import Bridge.CuspClass
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
public import OAI.NumberTheory.Transcendence.Geo.An.Etale

/-! Two conjugate branches through an arbitrary étale neighborhood of the
central point remain conjugate in the sense of Puiseux transport after base
change to the punctured line. No finiteness of the neighborhood is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Filter Topology Metric
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems Puiseux LaurentSeries
open scoped TensorProduct
set_option maxHeartbeats 1600000

namespace Paired
variable {R D B : Type} [CommRing R] [CommRing D] [CommRing B]
    [Algebra R D] [Algebra R B]

/-- The algebra map is formally unramified. Constant terms determine the
conjugacy of the two Taylor lifts. -/
theorem conjugate [Algebra.FormallyUnramified R D]
    {f g : D →+* PowerSeries ℂ} (σ : ℂ →+* ℂ)
    (base : ∀ a : R, mapHom σ (f (algebraMap R D a) : ℂ⸨X⸩) =
      (g (algebraMap R D a) : ℂ⸨X⸩))
    (center : ∀ d, σ (PowerSeries.constantCoeff (f d)) = PowerSeries.constantCoeff (g d)) :
    ∀ d, mapHom σ (f d : ℂ⸨X⸩) = (g d : ℂ⸨X⸩) := by
  have e : (PowerSeries.map σ).comp f = g := by
    apply Curves.Taylor.ext R
    · intro a
      apply (show Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ) from HahnSeries.ofPowerSeries_injective)
      have e' := base a
      rw [mapHom_coe] at e'
      exact e'
    · intro d
      rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact center d
  intro d
  rw [mapHom_coe]
  exact congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (DFunLike.congr_fun e d)

/-- Passage from the étale neighborhood to the actual punctured base. -/
theorem tensor {S : Setting B} {x : B →+* ℂ} {σ : ℂ →+* ℂ}
    (hx : S.Reports x) (hc : Conjugate S S σ)
    (u v : Sol (x.comp (algebraMap R B)) D)
    (f : Sol (S.float.comp (algebraMap R B)) D)
    (a : ∀ d, HasSumAt (f d) (q S.z) (u d))
    (b : ∀ d, HasSumAt (mapHom σ (f d)) (q S.z) (v d)) :
    Follows S S σ u.extendTensor.toRingHom v.extendTensor.toRingHom := by
  refine ⟨1,f.extendTensor.toRingHom,fun i => ?_,?_,?_⟩
  · rw [expand_one]
    exact f.extendTensor.commutes i
  · intro t
    simp only [PNat.one_coe, Nat.cast_one, div_one, Sol.coe_toRingHom]
    induction t with
    | add y z hy hz => rw [map_add,map_add]; exact hy.add hz
    | tmul j d =>
      rw [Sol.extendTensor_tmul,Sol.extendTensor_tmul]
      exact (hx.sum j).mul (a d) (q_ne _)
  · intro t
    simp only [PNat.one_coe, Nat.cast_one, div_one, Sol.coe_toRingHom]
    induction t with
    | add y z hy hz => rw [map_add,map_add,map_add]; exact hy.add hz
    | tmul j d =>
      rw [Sol.extendTensor_tmul,Sol.extendTensor_tmul,map_mul,hc]
      exact (hx.sum j).mul (b d) (q_ne _)

theorem lift_section [Algebra.Etale R D]
    {p : ℂ → R →+* ℂ} (hp : HolAt (fun t => Sp.pt (p t)) 0)
    (y : D →+* ℂ) (hy : y.comp (algebraMap R D) = p 0) :
    ∃ u : ℂ → D →+* ℂ, HolAt (fun t => Sp.pt (u t)) 0 ∧ u 0 = y ∧
      ∀ᶠ t in 𝓝 0, (u t).comp (algebraMap R D) = p t := by
  let j := algebraMap R D
  have hj : j.Etale := RingHom.etale_algebraMap.mpr inferInstance
  have : Etale (Sp.map j) := HasRingHomProperty.Spec_iff.mpr hj
  obtain ⟨a,ha,ha₀,he⟩ := ((Sp.map j).smoothAt (Sp.pt y).support).exists_ptSection
    (x := Sp.pt y)
  have ez : (Sp.map j).pt (Sp.pt y) = Sp.pt (p 0) := by
    rw [Sp.map_pt,Sp.toRingHom_pt,hy]
  rw [ez] at ha ha₀ he
  refine ⟨fun t => (a (Sp.pt (p t))).toRingHom,?_,by simp [ha₀],?_⟩
  · simpa [Function.comp_def] using ha.comp (f := fun t => Sp.pt (p t)) hp
  filter_upwards [hp.continuousAt.eventually he] with t ht
  have ww := congrArg (fun b : (Sp R).pt ℂ => b.toRingHom) ht
  simpa only [Function.comp_apply,id_eq,Sp.map_pt,Sp.toRingHom_pt] using ww

/-- The same radius works for every element of the coordinate ring. -/
theorem series {u : ℂ → D →+* ℂ} (hu : HolAt (fun t => Sp.pt (u t)) 0) :
    ∃ f : D →+* PowerSeries ℂ, (∀ d, PowerSeries.constantCoeff (f d) = u 0 d) ∧
      ∀ᶠ t in 𝓝 0, ∀ d, HasSumAt (f d : ℂ⸨X⸩) t (u t d) := by
  let h (d : D) : AnalyticAt ℂ (fun t => u t d) 0 :=
    ((Sp.regAt_pt_iff.mp hu).apply d).analyticAt
  let m : D →+* analyticAtSubalgebra 0 :=
    { toFun := fun d => ⟨fun t => u t d,h d⟩
      map_one' := Subtype.ext (funext fun t => map_one (u t))
      map_zero' := Subtype.ext (funext fun t => map_zero (u t))
      map_add' := fun a b => Subtype.ext (funext fun t => map_add (u t) a b)
      map_mul' := fun a b => Subtype.ext (funext fun t => map_mul (u t) a b) }
  refine ⟨(taylorSeriesHom 0).toRingHom.comp m,fun d => constantCoeff_taylorSeries _ _,?_⟩
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp hu.eventually
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht d
  have dif : DifferentiableOn ℂ (fun z => u z d) (ball 0 r) :=
    fun z hz => ((Sp.regAt_pt_iff.mp (small hz)).apply d).analyticAt.differentiableAt.differentiableWithinAt
  change HasSumAt (taylorSeries 0 (fun z => u z d) : ℂ⸨X⸩) t _
  rw [hasSumAt_coe]
  simpa using hasSum_taylorSeries dif ht

/-- The Taylor lift of a section restricts to the prescribed Laurent series
as soon as it represents the analytic parameter on the punctured disk. -/
theorem restrict {p : ℂ → R →+* ℂ} {u : ℂ → D →+* ℂ}
    {f : D →+* PowerSeries ℂ}
    (hu : ∀ᶠ t in 𝓝 0, (u t).comp (algebraMap R D) = p t)
    (hf : ∀ᶠ t in 𝓝 0, ∀ d, HasSumAt (f d : ℂ⸨X⸩) t (u t d))
    {S : Setting B}
    (hr : ∀ a : R, AtZero (S.float (algebraMap R B a)) (fun t => p t a)) (a : R) :
    (f (algebraMap R D a) : ℂ⸨X⸩) = S.float (algebraMap R B a) := by
  refine AtZero.unique ?_ (hr a)
  filter_upwards [(hu.and hf).filter_mono nhdsWithin_le_nhds] with t h
  rw [← h.1]
  exact h.2 _

theorem follows [Algebra.FormallyUnramified R D]
    {p : ℂ → R →+* ℂ} {u v : ℂ → D →+* ℂ} {σ : ℂ →+* ℂ}
    (hol : HolAt (fun t => Sp.pt (u t)) 0) (hol' : HolAt (fun t => Sp.pt (v t)) 0)
    (hy : ∀ d, σ (u 0 d) = v 0 d)
    (hu : ∀ᶠ t in 𝓝 0, (u t).comp (algebraMap R D) = p t)
    (hv : ∀ᶠ t in 𝓝 0, (v t).comp (algebraMap R D) = p t) :
    ∀ᶠ t in 𝓝 0, ∀ (S : Setting B) (x : B →+* ℂ), q S.z = t →
      S.Reports x → Conjugate S S σ →
      (∀ a : R, AtZero (S.float (algebraMap R B a)) (fun t' => p t' a)) →
      ∀ (j k : Sol (x.comp (algebraMap R B)) D),
        j.toRingHom = u t → k.toRingHom = v t →
        Follows S S σ j.extendTensor.toRingHom k.extendTensor.toRingHom := by
  obtain ⟨f,h₀,hf⟩ := series hol
  obtain ⟨g,k₀,hg⟩ := series hol'
  filter_upwards [hf,hg] with t ht ht' S x eq hs hc hr j k hj hk
  have a := restrict hu hf hr
  have b := restrict hv hg hr
  have c := conjugate (R := R) (f := f) (g := g) σ
    (fun i => by rw [a,b,hc]) (fun d => by rw [h₀,k₀,hy])
  let m : Sol (S.float.comp (algebraMap R B)) D :=
    ⟨(HahnSeries.ofPowerSeries ℤ ℂ).comp f,a⟩
  refine tensor hs hc j k m (fun d => ?_) (fun d => ?_)
  · change HasSumAt _ _ (j.toRingHom d)
    rw [eq,hj]
    exact ht d
  · change HasSumAt (mapHom σ (f d : ℂ⸨X⸩)) _ _
    rw [eq,c,← Sol.coe_toRingHom,hk]
    exact ht' d

#print axioms follows
#print axioms lift_section
end Paired
end AbsoluteHodge.Bridge.Disk.Shore
