module
public import Bridge.K1Rate
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport

/-! Transfer the archimedean estimate to the measured windings. At
each phase the field extension preserves both evaluations. The fee
bounds the time-scaled logarithmic cost including the pole depth. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open VolumeComparison.Puiseux
open scoped Alphabet Matrix.Norms.L2Operator

variable {K : Type} [Field K] {φ : K →+* qbar} {S : Bool → ℝ}

private lemma sturdy_of_tone {Y : Type} [Fintype Y] [DecidableEq Y] (g : Air Bool K Y)
    (σ : qbar →+* ℂ) (ℓ : PrescribedBranch K) {u C : ℝ}
    (h : ∀ θ : Spin, let x := tint ℓ.e ℓ.S θ
      AbsoluteM σ x (upU φ g).val ∧ ‖evalM σ x (upU φ g).val‖ ≤ Real.exp (C/u) ∧
      AbsoluteM σ x (upU φ g)⁻¹.val ∧ ‖evalM σ x (upU φ g)⁻¹.val‖ ≤ Real.exp (C/u) ∧
      (evalM σ x (upU φ g).val).det = 1) :
    ℓ.Sturdy (σ.comp φ) u C g := by
  intro θ
  have f := h θ
  dsimp only at f
  rw [← map_inv,upU_val,upU_val,absoluteM_up,absoluteM_up,evalM_up,evalM_up] at f
  obtain ⟨a,b,c,d,e⟩ := f
  exact ⟨⟨⟨⟨a,.top⟩,ValuationType.on_arch.mpr b⟩,
    ⟨⟨c,.top⟩,ValuationType.on_arch.mpr d⟩⟩,e ▸ norm_one⟩

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N M D : ℕ}
    {plan : Plan a.SectorChart N} {t : Tent V} {q : ArithmeticGates t (windings plan)}
    [NumberField K] {k η X : ℝ} (r : q.Receipt φ M X)

private lemma tone_cost (hf : ModeEstimates.Fit k η S D) (hd : ModeEstimates.Depth t S)
    {L : ℕ} (fee : ModeEstimates.fee t D M ≤ L) (n : ℕ) :
    ∀ᶠ i in atTop, (M * (ModeEstimates.count k η n Nat.succ i : ℝ) + r.H) * (1 + S false) ≤
        L * signal k n / VolumeComparison.tick i := by
  let := stave
  have h := Stave.soft hd hf M n zero_le_one
    (by exact_mod_cast hf.d_pos) t.eye q.e
  filter_upwards [Stave.tickGrowth hf.k_gt hf.pos n r.H (N := M) (Nat.cast_nonneg _)] with i hi
  rw [le_div_iff₀' (VolumeComparison.tick_pos i),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hi (add_nonneg zero_le_one (hd.pos false).le)).trans
    (h.rough.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fee) (signal_pos hf.k_gt n).le))

set_option maxHeartbeats 750000 in
theorem sturdy_gate (hf : ModeEstimates.Fit k η S D) (hd : ModeEstimates.Depth t S)
    (hs : Real.exp (-S true) < t.rs) (hz : Real.exp (-S false) < t.rw)
    {j : I} {p : a.Choice j} (hp : a.TunedIn p t.g)
    {L : ℕ} (fee : ModeEstimates.fee t D M ≤ L) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ z, (r.branchAt S).Sturdy (p.σ.comp φ)
      (VolumeComparison.tick i) (L * signal k n) (evaluate q φ k η n z i) := by
  refine Eventually.of_forall fun n => ?_
  filter_upwards [tone_cost r hf hd fee n] with i hi z
  apply sturdy_of_tone
  intro θ
  let x := tint (CompositeHeights.mesh q.e) S θ
  have hω : ‖x false‖ ^ q.e.val = Real.exp (-S false) :=
    Jet.norm_tint_pow (CompositeHeights.mesh q.e) S θ false
  have aud : t.Audible q.e (x true) (x false) := by
    refine ⟨?_,norm_pos_iff.mp (by simp [x,norm_tint]),hω.trans_lt hz⟩
    rw [← Jet.norm_tint_pow (CompositeHeights.mesh q.e) S θ true] at hs
    simpa [x,CompositeHeights.mesh,fuse] using hs
  let d := ModeEstimates.count k η n Nat.succ i
  have tone := (r.listen z p hp).tone _ _ aud (pageLen Nat.succ n) i d
  have arg : fuse (x true) (x false) = tint (r.branchAt S).e (r.branchAt S).S θ := by
    rw [(r.branchAt S).e_eq_mesh]
    funext b
    cases b <;> rfl
  have eq : upU φ (evaluate q φ k η n z i) = (q.loopData z).u (pageLen Nat.succ n) i d :=
    (r.split z).up _ _ _
  have cost : (M * (d : ℝ) + r.H) * (1 - Real.log (‖x false‖ ^ q.e.val)) ≤
      L * signal k n / VolumeComparison.tick i := by rwa [hω,Real.log_exp,sub_neg_eq_add]
  dsimp only
  rw [← arg,eq,tone.eval,tone.eval_inv]
  exact ⟨tone.abs,tone.cost.trans (Real.exp_le_exp.mpr cost),tone.abs_inv,
    tone.inverse.trans (Real.exp_le_exp.mpr cost),tone.det⟩

end AbsoluteHodge.Bridge.K1
