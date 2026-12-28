module
public import Bridge.CuspEnergyCompact
public import Bridge.CuspEnergyPull
public import Bridge.CuspEnergyBound
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Projective

/-! Uniform pointwise control of a fixed ambient form on arbitrary
holomorphic immersions, in the actual induced Kähler metric. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module Filter Topology Set
open scoped ComplexOrder
set_option maxHeartbeats 2800000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {τ : KForm X} {α : Form X} {k n m : ℕ} {C : ℝ}

theorem density_in_plot (p : Cn n → X) {t} (hp : HolAt p t)
    (b : Basis (Fin m) ℝ (Cn n)) (hb : Paired b)
    (pos : Positive (τ.form.eval p t))
    (da : α.HasDeg k) (H : BoundedAt τ α C (p t)) :
    density (τ.form.eval p t) b (α.eval p t) (α.eval p t) ≤
      ((finrank ℝ (Cn n) : ℂ)^k * (C:ℂ)) * density (τ.form.eval p t) b 1 1 := by
  obtain ⟨r,e,w,hw,hx,he⟩ := H
  have hh := (e.holIsoAt hx).holAt.comp hp
  let f := fderiv ℝ (e ∘ p) t
  have fj (v : Cn n) : f (J v) = J (f v) := by
    unfold f
    rw [(hh.analyticAt.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,J_apply,J_apply]
    exact map_smul (fderiv ℂ (e ∘ p) t) _ _
  have norm (v : Cn n) :
      flat (τ.form.eval e.symm (e (p t))) (f v) (f v) ≤ flat (τ.form.eval p t) v v := by
    rw [flat_apply,flat_apply,τ.form.eval_of_chart e hx hp.smoothAt,Ext.eval_pull,
      show (fun i => f (![v,J v] i)) = ![f v,J (f v)] by
        funext i;fin_cases i <;> simp [fj]]
  simp only [localDensity,eval_one (tests_chart e (e.map_source hx))] at he
  rw [α.eval_of_chart e hx hp.smoothAt]
  exact density_pull_bound pos hb (τ.positive e (e.map_source hx)) hw f norm (da.eval _ _) he

variable [CManifold X] (f : Y → X) (hf : HolImmersion f)
local notation "ρ" => τ.pull f hf
local notation "P₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem density_in_chart (e : Chart Y (Cn n)) (b : Basis (Fin m) ℝ (Cn n))
    (hb : Paired b) {y} (hy : y ∈ e.target)
    (da : α.HasDeg k) (H : BoundedAt τ α C (f (e.symm y))) :
    let w := (ρ).form.eval e.symm y
    let a := ((P₀) α).eval e.symm y
    density w b a a ≤ (((2*n : ℕ):ℂ)^k * (C:ℂ)) * density w b 1 1 := by
  have pos := (ρ).positive e hy
  change Positive (((P₀) τ.form).eval e.symm y) at pos
  rw [eval_pullGlobal (e.symm.smoothAt hy)] at pos
  have h := density_in_plot (τ := τ) (f ∘ e.symm)
    ((hf.holAt _).comp (e.symm.holIsoAt hy).holAt) b hb pos da H
  rw [real_dim,cn_dim] at h
  dsimp only [KForm.pull]
  rw [eval_pullGlobal (e.symm.smoothAt hy),eval_pullGlobal (e.symm.smoothAt hy)]
  exact h

variable [CManifold Y] [CompactSpace Y]

theorem dominated_ambient {s : ℕ} (hd : PureDim Y s)
    (da : α.HasDeg k) (h : ∀ x, BoundedAt τ α C x) :
    Dominated (ρ) ((P₀) α) (((2*s : ℕ):ℂ)^k * (C:ℂ)) 0 := by
  intro n e m b hb y hy
  have eq := pure_n hd e hy
  subst n
  rw [map_zero,add_zero,eval_sub,eval_smul,map_sub,map_smul,smul_eq_mul,sub_nonneg,
    energyDensity,energyDensity,(ρ).eval_density e hy,(ρ).eval_density e hy,
    eval_one (tests_chart e hy)]
  exact density_in_chart f hf e b hb hy da (h _)

#print axioms density_in_plot
#print axioms dominated_ambient
end AbsoluteHodge.Bridge.Disk.Shore
