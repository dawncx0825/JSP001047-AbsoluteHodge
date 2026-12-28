module
public import Bridge.OrbitFrameMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-! From precision at a mark to all three slots of the comparison
principle, via étale local coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Module
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
variable {u : Ultrafilter ℕ} {K : LogScale u} {W : Hall} {z : ℕ → W.Mark}
    {n : Type} [Fintype n] [DecidableEq n]

def Moves (F : W.Mark → Tape ℂ n) : Prop :=
  ∀ (m : ℕ) (p : (Fin m → ℂ) → W.Mark) (x : Fin m → ℂ), Glass p x → p x = W.zero →
    Motion (F ∘ p) x

theorem Accurate.coordinates (h : Accurate K z) {m : ℕ} (t : Fin m → W.A) :
    K.Tiny (seqGerm u fun j => view t (z j) - view t W.zero) := by
  rw [K.tiny_seqGerm]
  intro r hr
  filter_upwards [eventually_all.mpr (fun i => (K.tiny_seqGerm _).mp (h.tiny (t i)) r hr)]
    with j hj
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hj

theorem Accurate.nearby (h : Accurate K z) {F : W.Mark → Tape ℂ n} (hf : Moves F)
    (ξ : Splits) (r : Fin 3) {D : ℝ} (hd : 0 < D) :
    Nearby K ξ D r (fuse u fun _ => F W.zero) (fuse u fun j => F (z j)) := by
  obtain ⟨m,t,p,hp,he⟩ := exists_portal W.zero
  obtain ⟨M,hM,ha,hm⟩ := hf m p _ hp.glass he
  have ht := ((continuous_view t).tendsto W.zero).comp h.close
  apply nearby_of_tiny (M := fun j => M (view t (z j))) _ _ ξ r hd
  · have h' := hp.target
    rw [he] at h'
    filter_upwards [ht.eventually hm,h.close.eventually h'] with j hj hj'
    simpa only [Function.comp_apply,he,hj'] using hj
  intro i a
  have hh := tiny_apply ht (h.coordinates t) (ha i a).differentiableAt
  simpa only [Function.comp_apply,hM] using hh

end AbsoluteHodge.Bridge.OrbitFrame
