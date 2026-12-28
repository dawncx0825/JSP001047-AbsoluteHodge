module
public import Bridge.OrbitFramePrecision

/-! Transfer superexponential precision through local differentiable
functions and use the resulting motion in all three flag slots. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
variable {u : Ultrafilter ℕ} {K : LogScale u}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem tiny_apply {x : E} {y : ℕ → E}
    (hy : Tendsto y u (𝓝 x)) (he : K.Tiny (seqGerm u fun j => y j - x))
    {f : E → F} (hf : DifferentiableAt ℂ f x) :
    K.Tiny (seqGerm u fun j => f (y j) - f x) := by
  obtain ⟨C,hC,ho⟩ := (hf.isBigO_sub.comp_tendsto hy).exists_pos
  have hen : K.Tiny (seqGerm u fun j => ‖y j - x‖) := by
    simpa only [K.tiny_seqGerm,norm_norm] using he
  have hm : K.Tiny (seqGerm u fun j => C * ‖y j - x‖) :=
    (K.sub_const C).isMild.mul_tiny hen
  rw [K.tiny_seqGerm] at hm ⊢
  intro c hc
  filter_upwards [hm c hc,ho.bound] with j hj hj'
  exact hj'.trans ((le_abs_self _).trans hj)

theorem tiny_mist {x : UltraGerm u ℂ} (h : K.Tiny x) (ξ : Splits)
    (r : Fin 3) {D : ℝ} (hd : 0 < D) : Mist K ξ D r x := by
  have low {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
      ∃ S, Pitch K b S ∧ S.Low x := by
    have hp := Pitch.pow K hb
    refine ⟨_,hp,Below.low ?_ h.toLow⟩
    filter_upwards [hp.gap (Pitch.self K) hb' 1] with i hi
    simpa only [one_mul] using hi
  fin_cases r
  · exact h D hd
  · exact low (ξ.pos.trans_le ξ.le) ξ.lt
  · exact low ξ.pos (ξ.le.trans_lt ξ.lt)

variable {n : Type} [Fintype n] [DecidableEq n]

theorem nearby_of_tiny {M : ℕ → Matrix n n ℂ} {A B : ℕ → Tape ℂ n}
    (hp : ∀ᶠ j in u, FlagInterpolation.push (M j) (A j) = B j)
    (ht : ∀ i a, K.Tiny (seqGerm u fun j => M j i a - (1 : Matrix n n ℂ) i a))
    (ξ : Splits) (r : Fin 3) {D : ℝ} (hd : 0 < D) :
    Nearby K ξ D r (fuse u A) (fuse u B) := by
  refine ⟨matrixGerm u M,?_,?_⟩
  · rw [← fuse_push]
    exact fuse_congr hp
  intro i a
  rw [← matrixGerm_one u,← matrixGerm_sub]
  exact tiny_mist (ht i a) ξ r hd

end AbsoluteHodge.Bridge.OrbitFrame
