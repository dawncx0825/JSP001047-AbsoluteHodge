module
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalStar

/-! The complex Hessian of a logarithmic potential does not change
under multiplication by the squared modulus of a holomorphic unit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Set
open TopologicalSpace (Opens)
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 2200000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {U V : Opens X} {f g z : X → ℂ}

theorem weil_twist (v : Form X) : weilForm v = Form.weil v := by
  refine form_ext fun e y hy => ?_
  rw [eval_weilForm e hy,Form.eval_weil v (e.symm_regAt hy),
    weil_def,Ext.weil_eq_pull (fun x => J_apply x)]

def logCurv (f : X → ℂ) (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0) :=
  d (Form.weil (dlog f h a))

theorem logCurv_deg (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0) :
    (logCurv f h a).HasDeg 2 := ((hasDeg_dlog h a).twist I (-I)).d

theorem logCurv_restr (l : V ≤ U) (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0) :
    restr l (logCurv f h a) = logCurv f (h.mono l) (fun x hx => a x (l hx)) := by
  rw [logCurv,logCurv,← d_restr,Form.weil,← twist_restr]
  have e : restr l (dlog f h a) = dlog f (h.mono l) (fun x hx => a x (l hx)) :=
    pull_dlog (g := id) (hg := regOn_id) (mg := fun _ h => l h) h a
  rw [e]
  rfl

theorem logCurv_mul (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0)
    (k : SmoothOn g U) (b : ∀ x ∈ U, g x ≠ 0) :
    logCurv (fun x => f x * g x) (fun _ hx => (h hx).mul (k hx))
      (fun x hx => mul_ne_zero (a x hx) (b x hx)) =
      logCurv f h a + logCurv g k b := by
  unfold logCurv
  erw [dlog_mul h k a b,map_add,map_add]

theorem logCurv_hol (h : HolOn z U) (a : ∀ x ∈ U, z x ≠ 0) :
    logCurv z h.smoothOn a = 0 := by
  rw [logCurv,(hasType_dlog h a).weil_eq,map_smul,d_dlog,smul_zero]

theorem logCurv_conj (h : HolOn z U) (a : ∀ x ∈ U, z x ≠ 0) :
    logCurv (fun x => conj (z x)) (fun _ hx => (h hx).smoothAt.conj)
      (fun x hx => by simp [a x hx]) = 0 := by
  unfold logCurv
  erw [← bar_dlog h.smoothOn a,(hasType_dlog h a).bar.weil_eq,
    map_smul,d_bar,d_dlog,map_zero,smul_zero]

theorem logCurv_transition (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0)
    (k : SmoothOn g U) (b : ∀ x ∈ U, g x ≠ 0)
    (hz : HolOn z U) (nz : ∀ x ∈ U, z x ≠ 0)
    (eq : ∀ x ∈ U, f x = z x * conj (z x) * g x) :
    logCurv f h a = logCurv g k b := by
  have hc : SmoothOn (fun x => conj (z x)) U := fun _ hx => (hz hx).smoothAt.conj
  have nc : ∀ x ∈ U, conj (z x) ≠ 0 := fun x hx => by simp [nz x hx]
  have hp : SmoothOn (fun x => z x * conj (z x)) U :=
    fun _ hx => (hz hx).smoothAt.mul (hc hx)
  have np : ∀ x ∈ U, z x * conj (z x) ≠ 0 := fun x hx => mul_ne_zero (nz x hx) (nc x hx)
  have e : dlog f h a =
      dlog (fun x => z x * conj (z x) * g x) (fun _ hx => (hp hx).mul (k hx))
        (fun x hx => mul_ne_zero (np x hx) (b x hx)) := by
    rw [dlog_eq_iff]
    have q : ofFun f h = ofFun (fun x => z x * conj (z x) * g x)
        (fun _ hx => (hp hx).mul (k hx)) :=
      ofFun_inj.mpr (fun x hx => eq x hx)
    rw [q]
    exact (mul_dlog (f := fun x => z x * conj (z x) * g x)
      (U := U) (fun _ hx => (hp hx).mul (k hx)) (fun x hx => mul_ne_zero (np x hx) (b x hx))).symm
  refine (congrArg (fun v => d (Form.weil v)) e).trans ((logCurv_mul hp np k b).trans ?_)
  erw [logCurv_mul hz.smoothOn nz hc nc,logCurv_hol hz nz,logCurv_conj hz nz,zero_add,zero_add]

#print axioms logCurv_transition
#print axioms weil_twist
end AbsoluteHodge.Bridge.Disk.Shore
