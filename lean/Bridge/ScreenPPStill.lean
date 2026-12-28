module
public import Bridge.OrbitFramePortal
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AnalyticFlags

/-! An analytic flag chart at the base point gives uniformly bounded frames at all returns. A constant disk has zero derivative and furnishes the required scene. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open Filter Matrix FlagInterpolation MarkedSystems
open scoped Matrix.Norms.Frobenius Topology
variable {n : Type} [Fintype n] [DecidableEq n] {W : Hall} {u : Ultrafilter ℕ}
    {z : ℕ → W.Mark} {N : ℕ} {F : W.Mark → Tape ℂ n}

lemma Moves.still (h : Moves F) (hl : Tendsto z u (𝓝 W.zero)) (fits : Fits N (F W.zero)) :
    Scene u N (fun i _ => F (z i)) := by
  obtain ⟨m,t,p,hp,he⟩ := exists_portal W.zero
  let v := view t W.zero
  obtain ⟨M,hM,ha,hm⟩ := h m p _ hp.glass he
  obtain ⟨d,A,hA⟩ := exists_shows fits.finite
  let D (y : Fin m → ℂ) := M y * A
  have hD : D v = A := by simp [D,v,hM]
  have hu : ContinuousAt M v := by
    change ContinuousAt (fun y i j => M y i j) v
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  have hc : ContinuousAt D v := by
    exact hu.mul continuousAt_const
  have hi : ContinuousAt (fun y => (D y)⁻¹) v := by
    apply ContinuousAt.comp (f := D) _ hc
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv',hD]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hA.unit).ne_zero
  let B := max ‖D v‖ ‖(D v)⁻¹‖ + 1
  have hb : ‖D v‖ < B := lt_add_of_le_of_pos (le_max_left ..) one_pos
  have hb' : ‖(D v)⁻¹‖ < B := lt_add_of_le_of_pos (le_max_right ..) one_pos
  have hm' : ∀ᶠ y in 𝓝 v, IsUnit (M y) := by
    have hn : (M v).det ≠ 0 := by simp [v,hM]
    have hh : ContinuousAt (fun y => (M y).det) v :=
      (continuous_id.matrix_det (n := n) (R := ℂ)).continuousAt.comp hu
    filter_upwards [hh.eventually_ne hn] with y hy
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have ht := ((continuous_view t).tendsto W.zero).comp hl
  have hs := hp.target
  rw [he] at hs
  refine ⟨d,fun i _ => D (view t (z i)),B,hA.fits_iff.mp fits,?_⟩
  have hh : Tendsto Prod.fst ((u : Filter ℕ) ×ˢ 𝓝 (0:ℂ)) u := tendsto_fst
  filter_upwards [hh.eventually (ht.eventually (hc.norm (ge_mem_nhds hb))),
    hh.eventually (ht.eventually (hi.norm (ge_mem_nhds hb'))),hh.eventually (ht.eventually hm'),
    hh.eventually (ht.eventually hm),hh.eventually (hl.eventually hs)] with a hb₁ hb₂ unit mv eq
  refine ⟨analyticAt_const,hb₁,hb₂,?_,fun _ => .of_forall (fun _ => le_rfl),?_⟩
  · have e : push (M (view t (z a.1))) (F W.zero) = F (z a.1) := by
      simpa only [Function.comp_apply,he,eq] using mv
    exact e ▸ hA.push unit
  intro q y hy
  exact ⟨fun _ => y,⟨analyticAt_const,.of_forall fun _ => hy⟩,rfl,fun _ => by simp⟩

end AbsoluteHodge.Bridge.OrbitFrame
