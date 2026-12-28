module
public import Bridge.CuspHarmonicEstimate
import all OAI.NumberTheory.Transcendence.Geo.Kahler.ManifoldIntegral
import all OAI.NumberTheory.Transcendence.Geo.Kahler.Harmonic

/-! A pointwise upper bound on the density, modulo an exact form,
controls the normalized energy on every component. The Stokes term
allows a scalar potential to absorb a large logarithmic derivative. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module TopologicalSpace
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2500000

variable {X : Type} [TopologicalSpace X] [Plots X]

def NonnegativeTop (α : Form X) : Prop :=
  ∀ {n} (e : Chart X (Cn n)) {m} (b : Basis (Fin m) ℝ (Cn n)), Paired b →
    ∀ y ∈ e.target, 0 ≤ Ext.eval b (α.eval e.symm y)

theorem NonnegativeTop.mul_abs {α z : Form X} (h : NonnegativeTop α)
    (hz : z.HasDeg 0) : NonnegativeTop ((bar z * z) * α) := by
  intro n e m b hb y hy
  have deg : (bar z * z).HasDeg 0 := by simpa only [zero_add] using hz.bar.mul hz
  rw [eval_mul,deg.eval_deg_zero (e.symm.smoothAt hy),← Algebra.smul_def,
    map_smul,smul_eq_mul]
  refine mul_nonneg ?_ (h e b hb y hy)
  rw [value_mul,value_bar,mul_comm,Complex.mul_conj]
  exact ⟨Complex.normSq_nonneg _,rfl⟩

variable [CManifold X] [CompactSpace X] [MetrizableSpace X]

/-- The nonstrict variant of the chart argument in ManifoldIntegral. -/
theorem NonnegativeTop.integral {α : Form X} (h : NonnegativeTop α) :
    0 ≤ manifoldIntegral α := by
  obtain ⟨ι,_,P,_,eq⟩ := (existsIntegral X).choose_spec
  have nn (p : Patch X) y (hy : y ∈ p.e.target) :
      0 ≤ Ext.eval p.b ((p.cut α).eval p.e.symm y) := by
    rw [p.eval_cut _ (p.e.symm.smoothAt hy), map_smul]
    exact mul_nonneg ⟨p.nonneg_q _, rfl⟩ (h _ _ p.paired y hy)
  rw [manifoldIntegral, eq]
  simp only [chartIntegral_eq]
  exact Finset.sum_nonneg (fun i _ =>
    localIntegral_nonneg (compact_chart _ (P i).compact (P i).sub).measurableSet
      (fun _ hy => nn (P i) _ (image_chart _ (P i).sub hy)))

variable (τ : KForm X) {α ξ : Form X} {c : ℂ} {i : ℤ}

def energyDensity (a : Form X) := reverseForm (bar a) * τ.S a

def Dominated (a : Form X) (c : ℂ) (ξ : Form X) : Prop :=
  NonnegativeTop (c • energyDensity τ 1 + d ξ - energyDensity τ a)

theorem weighted_density (z : τ.harm 0) (da : α.HasDeg i) :
    τ.metric (z.val * α) (z.val * α) =
      manifoldIntegral ((bar z.val * z.val) * energyDensity τ α) := by
  have deg : (bar (z.val * α)).HasDeg i := by
    simpa only [zero_add] using ((τ.harm_deg z).mul da).bar
  rw [τ.metric_apply,energyDensity,reverseForm_eq deg,reverseForm_eq da.bar,
    τ.S_mul_deg_zero (τ.harm_deg z),map_mul bar]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (bar α), ← (τ.harm_deg z).comm_zero, mul_assoc]

theorem weighted_stokes (z : τ.harm 0) (ξ : Form X) :
    manifoldIntegral ((bar z.val * z.val) * d ξ) = 0 := by
  have deg : (bar z.val * z.val).HasDeg 0 := by
    simpa only [zero_add] using (τ.harm_deg z).bar.mul (τ.harm_deg z)
  have cl : d (bar z.val * z.val) = 0 := by
    rw [d_mul,d_bar,τ.harm_closed,map_zero,zero_mul,mul_zero,zero_add]
  have eq := manifoldIntegral_stokes ((bar z.val * z.val) * ξ)
  rwa [d_mul,cl,zero_mul,zero_add,deg.sign_eq,zpow_zero,one_smul] at eq

theorem weighted_bound (z : τ.harm 0) (da : α.HasDeg i) (h : Dominated τ α c ξ) :
    τ.metric (z.val * α) (z.val * α) ≤ c * τ.metric z.val z.val := by
  have h' := NonnegativeTop.integral (NonnegativeTop.mul_abs h (τ.harm_deg z))
  rw [mul_sub,mul_add,mul_smul_comm,map_sub,map_add,map_smul,smul_eq_mul,
    weighted_stokes,add_zero,← weighted_density τ z da,← weighted_density τ z hasDeg_one,
    mul_one,sub_nonneg] at h'
  exact h'

theorem energy_bound (s : ℕ) (da : α.HasDeg i) (h : Dominated τ α c ξ) :
    hodgeEnergy τ s α ≤
      (finrank ℂ (τ.harm 0) : ℂ) * ((s.factorial:ℂ)⁻¹ * c) := by
  letI := τ.normed
  letI := τ.ips
  have q (j) : τ.metric (zeroBasis τ j).val (zeroBasis τ j).val = 1 := by
    change inner ℂ (zeroBasis τ j) (zeroBasis τ j) = 1
    rw [orthonormal_iff_ite.mp (zeroBasis τ).orthonormal,if_pos rfl]
  have e : (finrank ℂ (τ.harm 0) : ℂ) * ((s.factorial:ℂ)⁻¹ * c) =
      ∑ _j : Fin (finrank ℂ (τ.harm 0)), (s.factorial:ℂ)⁻¹ * c := by
    simp
  rw [e]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa only [q,mul_one] using weighted_bound τ (zeroBasis τ j) da h

#print axioms weighted_bound
#print axioms energy_bound
end AbsoluteHodge.Bridge.Disk.Shore
