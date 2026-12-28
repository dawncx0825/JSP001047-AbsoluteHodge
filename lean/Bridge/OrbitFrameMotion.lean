module
public import Bridge.OrbitFrameTiny

/-! Simultaneous local trivialization of a finite flag from separate
analytic lifts of its vectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Module
open scoped Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.FlagInterpolation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type} [Fintype n] [DecidableEq n] {x : E}

def Motion (F : E → Tape ℂ n) (x : E) : Prop :=
  ∃ M : E → Matrix n n ℂ, M x = 1 ∧ (∀ i j, AnalyticAt ℂ (fun y => M y i j) x) ∧
    ∀ᶠ y in 𝓝 x, push (M y) (F x) = F y

theorem motion_of_chart {F : E → Tape ℂ n} {C : E → Matrix n n ℂ}
    (hu : IsUnit (C x)) (ha : ∀ i j, AnalyticAt ℂ (fun y => C y i j) x)
    {G : Tape ℂ n} (hf : ∀ᶠ y in 𝓝 x, push (C y) G = F y) : Motion F x := by
  refine ⟨fun y => C y * (C x)⁻¹,matR hu,?_,?_⟩
  · intro i j
    simp_rw [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ (fun k _ => (ha i k).fun_mul analyticAt_const)
  filter_upwards [hf] with y hy
  rw [push_mul,← hf.self_of_nhds,push_left hu,hy]

theorem motion_of_lifts {F : E → Tape ℂ n} {N : ℕ} (hf : Fits N (F x))
    (ha : ∀ y, Antitone (F y)) (hd : ∀ y i, finrank ℂ (F y i) = finrank ℂ (F x i))
    (hl : ∀ i v, v ∈ F x i → ∃ s : E → n → ℂ, AnalyticAt ℂ s x ∧
      (∀ᶠ y in 𝓝 x, s y ∈ F y i) ∧ s x = v) : Motion F x := by
  obtain ⟨d,A,hA⟩ := exists_shows hf.finite
  choose s hs hv he using fun j => hl (d j) _ (hA.maps.col j)
  let C : E → Matrix n n ℂ := fun y => Matrix.of fun i j => s j y i
  have hC : C x = A := Matrix.ext fun i j => congrFun (he j) i
  have hol (i j) : AnalyticAt ℂ (fun y => C y i j) x := analyticAt_pi_iff.mp (hs j) i
  have hu : IsUnit (C x) := hC.symm ▸ hA.unit
  have hdet : ContinuousAt (fun y => (C y).det) x := by
    simp_rw [det_apply']
    have hc (i j) : ContinuousAt (fun y => C y i j) x := (hol i j).continuousAt
    fun_prop
  apply motion_of_chart hu hol (G := std d)
  filter_upwards [hdet.eventually_ne ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero,
      eventually_all.mpr hv] with y hy hy'
  have hu' : IsUnit (C y) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have hm : push (C y) (std d) ≤ F y := push_le.mpr ((maps_std_left (ha y)).mpr hy')
  have dim (D : Matrix n n ℂ) (hD : IsUnit D) i :
      finrank ℂ (push D (std d) i) = finrank ℂ (std (R := ℂ) d i) :=
    ((std d i).equivMapOfInjective D.mulVecLin (mulVec_injective_of_isUnit hD)).finrank_eq.symm
  funext i
  exact Submodule.eq_of_le_of_finrank_eq (hm i)
    (by rw [dim _ hu',hd y,← hA.eq,dim _ hA.unit])

end AbsoluteHodge.Bridge.OrbitFrame
