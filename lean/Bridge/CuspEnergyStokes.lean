module
public import Bridge.CuspEnergyLaplacian

/-! A scalar cutoff g whose differential is p v, with 0 ≤ p ≤ ε.
The scalar Laplacian is only bounded where g does not vanish. The
Stokes primitive ε g ⋆v therefore controls the actual Dirichlet energy
even if v has very large derivatives where the cutoff is zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    (τ : KForm X) {g v : Form X} {C ε : ℝ} {n m : ℕ}

theorem cutoff_primitive (dg : g.HasDeg 0) (dv : v.HasDeg 1) :
    d (g * τ.S v) = d g * τ.S v - (g * τ.δ v) * energyDensity τ 1 := by
  have e : energyDensity τ 1 = τ.S 1 := by
    rw [energyDensity,map_one bar,reverseForm_eq hasDeg_one]
    simp [revCoeff]
  have h : τ.S (τ.δ v) = τ.δ v * τ.S 1 := by
    have he := τ.S_mul_deg_zero (delta_zero τ dv) 1
    rwa [mul_one] at he
  rw [d_mul,dg.sign_eq,zpow_zero,one_smul,e,← neg_neg (d (τ.S v)),← τ.S_δ,
    h,mul_neg,← mul_assoc,sub_eq_add_neg]

theorem unit_cutoff_bound (hc : 0 ≤ C) (hv : bar v = v) (x : X)
    (hg : 0 ≤ g.value x) (hle : g.value x ≤ 1)
    (h : g.value x ≠ 0 → ‖(τ.δ v).value x‖ ≤ C) :
    (g * τ.δ v).value x ≤ (C : ℂ) := by
  rw [value_mul]
  by_cases e : g.value x = 0
  · rw [e,zero_mul]
    exact_mod_cast hc
  have r : conj ((τ.δ v).value x) = (τ.δ v).value x := by rw [← value_bar,← τ.δ_bar,hv]
  have hi := Complex.conj_eq_iff_im.mp r
  have u : (τ.δ v).value x ≤ (C : ℂ) :=
    ⟨(Complex.re_le_norm _).trans (h e),hi⟩
  exact (mul_le_mul_of_nonneg_left u hg).trans
    (mul_le_of_le_one_left (by exact_mod_cast hc) hle)

theorem cutoff_differential (e : Chart X (Cn n)) (b : Basis (Fin m) ℝ (Cn n))
    (hb : Paired b) {y} (hy : y ∈ e.target) (hε : 0 ≤ ε)
    (dg : g.HasDeg 0) (dv : v.HasDeg 1) (rg : bar g = g) (rv : bar v = v)
    {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ ε) (eq : (d g).EqAt ((p:ℂ) • v) (e.symm y)) :
    Ext.eval b ((energyDensity τ (d g)).eval e.symm y) ≤
      (ε:ℂ) * Ext.eval b ((d g * τ.S v).eval e.symm y) := by
  have r : reverseForm (bar v) = v := by
    rw [rv,reverseForm_eq dv,show revCoeff 1 = 1 by simp [revCoeff],one_smul]
  have r' : reverseForm (bar (d g)) = d g := by
    have h : (d g).HasDeg 1 := dg.d
    rw [← d_bar,rg,reverseForm_eq h,show revCoeff 1 = 1 by simp [revCoeff],one_smul]
  have h0 : 0 ≤ Ext.eval b ((v * τ.S v).eval e.symm y) := by
    have h := density_nonneg (τ.positive e hy) hb (v.eval e.symm y)
    rwa [← τ.eval_density e hy,r] at h
  have u : (d g).eval e.symm y = (p:ℂ) • v.eval e.symm y :=
    eq.eval.trans (eval_smul ..)
  rw [energyDensity,r',eval_mul,eval_mul,u,τ.eval_S e hy,u,map_smul,← τ.eval_S e hy,
    smul_mul_assoc,mul_smul_comm,smul_mul_assoc,← eval_mul]
  simp only [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (mul_nonneg (by exact_mod_cast hp) h0)

theorem cutoff_dominated (hc : 0 ≤ C) (hε : 0 ≤ ε)
    (dg : g.HasDeg 0) (dv : v.HasDeg 1) (rg : bar g = g) (rv : bar v = v)
    (range : ∀ x, 0 ≤ g.value x ∧ g.value x ≤ 1)
    (sl : ∀ x, ∃ p : ℝ, 0 ≤ p ∧ p ≤ ε ∧ (d g).EqAt ((p:ℂ) • v) x)
    (h : ∀ x, g.value x ≠ 0 → ‖(τ.δ v).value x‖ ≤ C) :
    Dominated τ (d g) ((ε:ℂ)*C) ((ε:ℂ) • (g * τ.S v)) := by
  intro n e m b hb y hy
  obtain ⟨p,hp,hl,eq⟩ := sl (e.symm y)
  have h1 := cutoff_differential τ e b hb hy hε dg dv rg rv hp hl eq
  have h2 := unit_cutoff_bound τ hc rv (e.symm y) (range _).1 (range _).2 (h _)
  have h0 : 0 ≤ Ext.eval b ((energyDensity τ 1).eval e.symm y) := by
    rw [energyDensity,τ.eval_density e hy]
    exact density_nonneg (τ.positive e hy) hb _
  have d0 : (g * τ.δ v).HasDeg 0 := dg.mul (delta_zero τ dv)
  rw [map_smul,cutoff_primitive τ dg dv,eval_sub,eval_add,eval_smul,eval_smul,eval_sub,
    eval_mul (g * τ.δ v),d0.eval_deg_zero (e.symm.smoothAt hy),← Algebra.smul_def]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,sub_nonneg,mul_sub]
  apply h1.trans
  rw [← add_sub_assoc,le_sub_iff_add_le,add_comm,add_le_add_iff_right]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hε)) h0

#print axioms cutoff_dominated
end AbsoluteHodge.Bridge.Disk.Shore
