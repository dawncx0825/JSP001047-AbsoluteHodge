module
public import Bridge.CuspMetricFamily

/-! Uniform pointwise control of a fixed ambient form on arbitrary
holomorphic immersions, in any stronger Kähler metric. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module Filter Topology Set
open scoped ComplexOrder
set_option maxHeartbeats 2800000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {τ : KForm X} {α : Form X} {k n m : ℕ} {C : ℝ}

theorem gain_in_plot (p : Cn n → X) {t} (hp : HolAt p t)
    (b : Basis (Fin m) ℝ (Cn n)) (hb : Paired b)
    {ω : Ext (Cn n)} (pos : Positive ω)
    (strong : ∀ v, flat (τ.form.eval p t) v v ≤ flat ω v v)
    (da : α.HasDeg k) (H : BoundedAt τ α C (p t)) :
    density ω b (α.eval p t) (α.eval p t) ≤
      ((finrank ℝ (Cn n) : ℂ)^k * (C:ℂ)) * density ω b 1 1 := by
  obtain ⟨r,e,w,hw,hx,he⟩ := H
  have hh := (e.holIsoAt hx).holAt.comp hp
  let f := fderiv ℝ (e ∘ p) t
  have fj (v : Cn n) : f (J v) = J (f v) := by
    unfold f
    rw [(hh.analyticAt.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,J_apply,J_apply]
    exact map_smul (fderiv ℂ (e ∘ p) t) _ _
  have norm (v : Cn n) :
      flat (τ.form.eval e.symm (e (p t))) (f v) (f v) ≤ flat ω v v := by
    refine le_trans ?_ (strong v)
    rw [flat_apply,flat_apply,τ.form.eval_of_chart e hx hp.smoothAt,Ext.eval_pull,
      show (fun i => f (![v,J v] i)) = ![f v,J (f v)] by
        funext i;fin_cases i <;> simp [fj]]
  simp only [localDensity,eval_one (tests_chart e (e.map_source hx))] at he
  rw [α.eval_of_chart e hx hp.smoothAt]
  exact density_pull_bound pos hb (τ.positive e (e.map_source hx)) hw f norm (da.eval _ _) he

variable [CManifold X] (f : Y → X) (hf : HolImmersion f)
local notation "ρ" => τ.pull f hf
local notation "P₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem gain_in_chart {S : KForm Y} (hs : Stronger S (ρ)) (e : Chart Y (Cn n)) (b : Basis (Fin m) ℝ (Cn n))
    (hb : Paired b) {y} (hy : y ∈ e.target)
    (da : α.HasDeg k) (H : BoundedAt τ α C (f (e.symm y))) :
    let w := S.form.eval e.symm y
    let a := ((P₀) α).eval e.symm y
    density w b a a ≤ (((2*n : ℕ):ℂ)^k * (C:ℂ)) * density w b 1 1 := by
  have ht (v) := hs e hy v
  change ∀ v, flat (((P₀) τ.form).eval e.symm y) v v ≤ _ at ht
  simp only [eval_pullGlobal (e.symm.smoothAt hy)] at ht
  have h := gain_in_plot (τ := τ) (f ∘ e.symm)
    ((hf.holAt _).comp (e.symm.holIsoAt hy).holAt) b hb (S.positive e hy) ht da H
  rw [real_dim,cn_dim] at h
  dsimp only
  rw [eval_pullGlobal (e.symm.smoothAt hy)]
  exact h

#print axioms gain_in_chart
end AbsoluteHodge.Bridge.Disk.Shore
