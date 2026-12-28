module
public import Bridge.CuspMetricFamily
import Mathlib.Tactic.Linarith

/-! Every cutoff factor gains a full power of the slope in the
squared pointwise norm. No orthogonality of different axes is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Module
open scoped ComplexOrder
set_option maxHeartbeats 2800000
variable {I : Type*} {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {S : KForm Y} {n m : ℕ} {g : I → Form Y} {M : ℝ}

def chainForm (g : I → Form Y) (l : List I) :=
  (l.map (fun i => d (g i))).prod

theorem chain_degree (dg : ∀ i, (g i).HasDeg 0) (l : List I) :
    (chainForm g l).HasDeg (l.length:ℤ) := by
  induction l with
  | nil => exact hasDeg_one
  | cons i l ih =>
    rw [chainForm,List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_comm]
    exact (dg i).d.mul ih

variable (dg : ∀ i, (g i).HasDeg 0) (rg : ∀ i, bar (g i) = g i)
    (hM : 0 ≤ M) (hs : SlopeControl S g M)
    (e : Chart Y (Cn n)) (b : Basis (Fin m) ℝ (Cn n))
    (hb : Paired b) {y} (hy : y ∈ e.target)
local notation "ω" => S.form.eval e.symm y

include dg rg hM hs hb hy

theorem slope_wedge (i : I) (x : Ext (Cn n)) :
    let w := (d (g i)).eval e.symm y
    density (ω) b (w*x) (w*x) ≤ (M:ℂ) * density (ω) b x x := by
  have h := S.positive e hy
  obtain ⟨l,hl⟩ := differential_real (dg i) (rg i) e hy
  obtain ⟨v,hv⟩ := h.exists_flat l
  rw [← hv] at hl
  dsimp only
  rw [hl]
  refine (density_wedge h hb v x).trans
    (mul_le_mul_of_nonneg_right ?_ (density_nonneg h hb x))
  have a := hs i e hy v
  have p : 0 ≤ (flat (ω) v v).re := (flat_nonneg h v).1
  rw [hl,Ext.eval_ι,Matrix.cons_val_zero,flat_re h v,Complex.norm_real,
    Real.norm_of_nonneg p,Complex.ofReal_re] at a
  rw [flat_re h v,Complex.real_le_real]
  nlinarith

theorem slope_chain (l : List I) (α : Form Y) :
    let x := (chainForm g l * α).eval e.symm y
    let a := α.eval e.symm y
    density (ω) b x x ≤ (M:ℂ)^l.length * density (ω) b a a := by
  induction l with
  | nil => simp [chainForm]
  | cons i l ih =>
    dsimp only at ih ⊢
    rw [show chainForm g (i::l) = d (g i) * chainForm g l by
          rw [chainForm,chainForm,List.map_cons,List.prod_cons],
      mul_assoc,eval_mul (d _),List.length_cons,pow_succ',mul_assoc]
    exact (slope_wedge dg rg hM hs e b hb hy i _).trans
      (mul_le_mul_of_nonneg_left ih (by exact_mod_cast hM))

#print axioms slope_chain
end AbsoluteHodge.Bridge.Disk.Shore
