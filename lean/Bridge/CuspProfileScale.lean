module
public import Bridge.CuspLogProfile

/-! Rescaling a single profile ensures an inner radius which is a
fixed multiple of the outer radius. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.LogProfile
open Real
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {R ε : ℝ} (L : LogProfile 1 ε) (p : 0 < R)

def rescale (p : 0 < R) : LogProfile R ε := by
  let h := fun x => R * L.h (x/R)
  let f := fun x => L.f (x-log R)
  have eq (x) (hx : 0 ≤ x) : f (log (h x)) = L.f (log (L.h (x/R))) := by
    unfold h f
    rw [log_mul p.ne' (L.pos _ (div_nonneg hx p.le)).ne',add_sub_cancel_left]
  refine ⟨h,f,R*L.δ,mul_pos p L.small,
    contDiff_const.mul (L.smooth_h.comp (contDiff_id.div_const R)),
    L.smooth_f.comp (contDiff_id.sub contDiff_const),
    fun x hx => mul_pos p (L.pos _ (div_nonneg hx p.le)),?_,?_,?_,fun x => L.range _,?_⟩
  · intro x hx
    unfold h
    rw [L.outside _ ((lt_div_iff₀' p).mpr hx),mul_div_cancel₀ _ p.ne']
  · intro x hx
    rw [eq x (p.le.trans hx)]
    exact L.high _ ((one_le_div p).mpr hx)
  · intro x hx le
    rw [eq x hx]
    exact L.low _ (div_nonneg hx p.le) ((div_le_iff₀' p).mpr le)
  · intro x
    have e : HasDerivAt f (deriv L.f (x-log R) * 1) x :=
      (L.smooth_f.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id' x).sub_const _)
    rw [e.deriv,mul_one]
    exact L.deriv_range _

theorem rescale_inner : (L.rescale p).δ = R * L.δ := rfl

#print axioms rescale
end AbsoluteHodge.Bridge.Disk.Shore.LogProfile
