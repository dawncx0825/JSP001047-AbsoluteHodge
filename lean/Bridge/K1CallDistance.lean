module
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
public import Mathlib.MeasureTheory.Integral.Prod

/-! From H12 to a distance estimate. A lattice clip removes the common
offset exactly. The two directed calls are integrated together. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set
variable {X Y : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
  [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y] {h b : ℝ}

def bothCalls (x y : X) (s : ℝ) := call x y s + call y x s

theorem offset_distance (x y : X) (hh : 0 < h) (hb : 0 ≤ b)
    {e : ℝ → ℝ} (hi : IntegrableOn e (Ioi 0))
    (bound : ∀ s : ℝ, 0 ≤ s → bothCalls x y (h*s+b) ≤ h * e s) :
    dist x y ≤ h * Real.sqrt (2 * ∫ s in Ioi 0, e s) + b := by
  let z := clip x y b
  have step (s : ℝ) (hs : 0 ≤ s) : bothCalls x z (h*s) ≤ h * e s := by
    have ht := mul_nonneg hh.le hs
    unfold bothCalls z
    rw [call_clip_right _ _ _ ht,call_clip_left _ _ hb ht]
    exact bound s hs
  have scaled : IntegrableOn (fun s => bothCalls x z (h*s)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff (bothCalls x z) 0 hh).mpr
    exact (integrable_call_Ioi x z _).add (integrable_call_Ioi z x _)
  have cmp := setIntegral_mono_on scaled (hi.const_mul h) measurableSet_Ioi
    (fun s hs => step s (Set.mem_Ioi.mp hs).le)
  rw [integral_comp_mul_left_Ioi (bothCalls x z) 0 hh, mul_zero,smul_eq_mul,
    integral_const_mul, ← div_eq_inv_mul, div_le_iff₀ hh] at cmp
  have sq : dist x z ^ 2 ≤ (h * Real.sqrt (2 * ∫ s in Ioi 0, e s))^2 := by
    rw [Priced.dist_sq,mul_pow]
    change 2 * (∫ s in Ioi 0, bothCalls x z s) ≤ _
    have le (x : ℝ) : x ≤ (Real.sqrt x)^2 := by
      rcases le_total x 0 with h|h
      · exact h.trans (sq_nonneg _)
      · exact (Real.sq_sqrt h).symm.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le (2 * ∫ s in Ioi 0, e s)) (sq_nonneg h))
    linarith only [cmp]
  exact (dist_triangle x z y).trans (add_le_add
    (le_of_sq_le_sq sq (by positivity)) (clip_strip x y hb).dist_le)

theorem averaged_distance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (x y : X) (p q : Ω → Y) (hh : 0 < h) (hb : 0 ≤ b)
    (meas : AEStronglyMeasurable (fun z : Ω × ℝ => bothCalls (p z.1) (q z.1) z.2)
      (μ.prod (volume.restrict (Ioi 0))))
    (fin : Integrable (fun a => dist (p a) (q a)^2) μ)
    (bound : ∀ s : ℝ, 0 ≤ s → bothCalls x y (h*s+b) ≤
      h * ∫ a, bothCalls (p a) (q a) s ∂μ) :
    dist x y ≤ h * Real.sqrt (∫ a, dist (p a) (q a)^2 ∂μ) + b := by
  let c a s := bothCalls (p a) (q a) s
  have eq (a) : dist (p a) (q a)^2 = 2 * ∫ s in Ioi 0, c a s := Priced.dist_sq ..
  have hi : Integrable (Function.uncurry c) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff meas).mpr ⟨.of_forall (fun a =>
      (integrable_call (p a) (q a)).add (integrable_call (q a) (p a))),?_⟩
    have nn a s : 0 ≤ c a s := add_nonneg (call_nonneg ..) (call_nonneg ..)
    have e a : ∫ s in Ioi 0, c a s = dist (p a) (q a)^2 / 2 := by rw [eq];ring
    change Integrable (fun a => ∫ s in Ioi 0, ‖c a s‖) μ
    simp_rw [Real.norm_of_nonneg (nn _ _),e]
    exact fin.div_const 2
  simp_rw [eq]
  rw [integral_const_mul,integral_integral_swap hi]
  exact offset_distance x y hh hb (e := fun s => ∫ a, c a s ∂μ) hi.integral_prod_right bound

#print axioms offset_distance
#print axioms averaged_distance
end AbsoluteHodge.Bridge.K1
