module
public import Bridge.CuspMetricWedge
public import Bridge.CuspMetricGain
public import Bridge.CuspMetricSum
import Mathlib.Tactic.Ring

/-! A single graded summand in the iterated boundary cutoff. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Module
open scoped ComplexOrder
set_option maxHeartbeats 3100000
variable {I : Type*} {X Y : Type}
    [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {τ : KForm X} {S : KForm Y} (P : I → LogPole X)
    (f : Y → X) (hf : HolImmersion f)
    {R ε M C : ℝ} (L : LogProfile R ε) {n m k r : ℕ}
local notation "p₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem chain_pull (l : List I) :
    (p₀) (chainForm (fun i => (P i).g L) l) = chainForm (fun i => ((P i).pull f hf.holAt).g L) l := by
  induction l with
  | nil => simp [chainForm]
  | cons i l ih =>
    have de : (p₀) (d ((P i).g L)) = d (((P i).pull f hf.holAt).g L) :=
      (show (p₀) (d ((P i).g L)) = d ((p₀) ((P i).g L)) from (d_pull _).symm).trans
        (congrArg d (cutoff_pull (P i) f hf L))
    simp only [chainForm,List.map_cons,List.prod_cons,map_mul,de] at ih ⊢
    rw [ih]

def termConstant (n r a : ℕ) (M C : ℝ) := M^a * (((2*n:ℕ):ℝ)^r * C)

theorem chain_term (e : Chart Y (Cn n)) (b : Basis (Fin m) ℝ (Cn n)) (hb : Paired b)
    {y} (hy : y ∈ e.target) (he : 0 ≤ ε) (hle : ε ≤ 1) (hM : 0 ≤ M)
    (hs : Stronger S (τ.pull f hf)) (hc : SlopeControl S (fun i => ((P i).pull f hf.holAt).g L) (ε*M))
    (l : List I) (hl : k ≤ l.length) {γ h : Form X} (dγ : γ.HasDeg r)
    (cp : 0 ≤ C) (hγ : ∀ x, BoundedAt τ γ C x) (dh : h.HasDeg 0)
    (ch : ∀ x, ‖h.value x‖ ≤ 1) :
    let ω := S.form.eval e.symm y
    let x := ((p₀) (h * (chainForm (fun i => (P i).g L) l * γ))).eval e.symm y
    density ω b x x ≤ (termConstant n r l.length M C:ℂ) * ((ε:ℂ)^k * density ω b 1 1) := by
  have dg : ∀ i, ((fun i => ((P i).pull f hf.holAt).g L) i).HasDeg 0 := fun i => ((P i).pull f hf.holAt).g_degree L
  have rg : ∀ i, bar ((fun i => ((P i).pull f hf.holAt).g L) i) = (fun i => ((P i).pull f hf.holAt).g L) i := fun i => ((P i).pull f hf.holAt).g_real L
  have t := slope_chain dg rg (mul_nonneg he hM) hc e b hb hy l ((p₀) γ)
  have u := gain_in_chart f hf hs e b hb hy dγ (hγ _)
  have hh : ((p₀) h).eval e.symm y = algebraMap ℂ _ (h.value (f (e.symm y))) := by
    rw [eval_pullGlobal (e.symm.smoothAt hy)]
    exact dh.eval_deg_zero ((hf.holAt _).smoothAt.comp (e.symm.smoothAt hy))
  dsimp only
  rw [map_mul,map_mul,chain_pull P f hf L,eval_mul ((p₀) h),hh,← Algebra.smul_def]
  apply (density_coeff (S.positive e hy) hb (ch _) _).trans
  apply t.trans
  apply le_trans (mul_le_mul_of_nonneg_left u
    (pow_nonneg (by exact_mod_cast mul_nonneg he hM : 0 ≤ ((ε*M:ℝ):ℂ)) _))
  rw [← mul_assoc,← mul_assoc (termConstant n r l.length M C:ℂ)]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg (S.positive e hy) hb _)
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he hle hl)
    (show 0 ≤ termConstant n r l.length M C by unfold termConstant;positivity)
  have v := Complex.real_le_real.mpr q
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at v
  refine le_trans ?_ v
  unfold termConstant
  push_cast
  exact le_of_eq (by simp only [mul_pow];ring)

#print axioms chain_term
end AbsoluteHodge.Bridge.Disk.Shore
