module
public import Bridge.CuspEnergyAmbient

/-! Wedge the cutoff differential with a fixed ambient form. Only
the region where the cutoff is moving contributes to the estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2700000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {g : Form Y} {α : Form X} {n m k : ℕ} {C : ℝ}

theorem differential_real (dg : g.HasDeg 0) (rg : bar g = g)
    (e : Chart Y (Cn n)) {y} (hy : y ∈ e.target) :
    ∃ l : Cn n →L[ℝ] ℝ, (d g).eval e.symm y = Ext.ι (Complex.ofRealCLM.comp l) := by
  let w := fderiv ℝ (g.value ∘ e.symm) y
  have h : (d g).eval e.symm y = Ext.ι w := dg.eval_d_deg_zero (tests_chart e hy)
  have eq : Cov.bar w = w := by
    rw [← Ext.ι_inj,← Ext.bar_ι,← h,← eval_bar,← d_bar,rg]
  refine ⟨Complex.reCLM.comp w,h.trans (congrArg Ext.ι ?_)⟩
  ext z
  apply Complex.ext
  · rfl
  · exact Complex.conj_eq_iff_im.mp ((Cov.bar_apply w z).symm.trans (DFunLike.congr_fun eq z))

variable [CompactSpace Y] {τ : KForm X} {ρ : KForm Y}
    {β γ ξ : Form Y} {c K : ℂ}

theorem dominated_of_density (h : Dominated ρ β c ξ) (hk : 0 ≤ K)
    (e : ∀ {n} (e : Chart Y (Cn n)) {m} (b : Basis (Fin m) ℝ (Cn n)), Paired b →
      ∀ y ∈ e.target, Ext.eval b ((energyDensity ρ γ).eval e.symm y) ≤
        K * Ext.eval b ((energyDensity ρ β).eval e.symm y)) :
    Dominated ρ γ (K*c) (K • ξ) := by
  intro n a m b hb y hy
  have q := h a b hb y hy
  rw [eval_sub,eval_add,eval_smul,map_sub,map_add,map_smul,smul_eq_mul,sub_nonneg] at q
  rw [map_smul,eval_sub,eval_add,eval_smul,eval_smul,map_sub,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,sub_nonneg]
  apply (e a b hb y hy).trans
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left q hk

variable (f : Y → X) (hf : HolImmersion f)
local notation "R₀" => τ.pull f hf
local notation "P₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem dominated_wedge {s : ℕ} (hd : PureDim Y s) (da : α.HasDeg k)
    (dg : g.HasDeg 0) (rg : bar g = g) (hc : 0 ≤ C)
    (h : ∀ y, ¬ (d g).ZeroAt y → BoundedAt τ α C (f y))
    (q : Dominated (R₀) (d g) c ξ) :
    let K : ℂ := (((2*s : ℕ):ℂ)^k * (C:ℂ))
    Dominated (R₀) (d g * (P₀) α) (K*c) (K • ξ) := by
  dsimp only
  apply dominated_of_density q (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (by exact_mod_cast hc))
  intro n e m b hb y hy
  have eq := pure_n hd e hy
  subst n
  rw [energyDensity,energyDensity,(R₀).eval_density e hy,(R₀).eval_density e hy,eval_mul]
  by_cases z : (d g).ZeroAt (e.symm y)
  · have u : (d g).eval e.symm y = 0 := z.eval.trans (eval_zero ..)
    simp [u]
  obtain ⟨l,hl⟩ := differential_real dg rg e hy
  rw [hl]
  exact density_wedge_le ((R₀).positive e hy) hb
    (density_in_chart f hf e b hb hy da (h _ z)) l

#print axioms differential_real
#print axioms dominated_wedge
end AbsoluteHodge.Bridge.Disk.Shore
