module
public import Bridge.OffLocalize
public import Bridge.CuspLogPole

/-! The local norm square of a holomorphic equation times a smooth
positive factor defines a pole with globally smooth log curvature.
This applies to individual divisors without a very ampleness hypothesis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
open TopologicalSpace (Opens)
open scoped ComplexConjugate
set_option maxHeartbeats 1700000

theorem curvature_of_local {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [T2Space X] (r : X → ℝ)
    (sm : ∀ x, SmoothAt (fun y => (r y : ℂ)) x)
    (nn : ∀ x, 0 ≤ r x)
    (loc : ∀ x, ∃ (f : X → ℂ) (g : X → ℝ), ∀ᶠ y in 𝓝 x, HolAt f y ∧
      SmoothAt (fun z => (g z : ℂ)) y ∧ 0 < g y ∧ r y = ‖f y‖^2 * g y) :
    ∃ P : LogPole X, P.r = r := by
  have cont : Continuous r := continuous_iff_continuousAt.mpr fun x => (sm x).re.continuousAt
  let U : Opens X := ⟨{x | r x ≠ 0},isOpen_ne_fun cont continuous_const⟩
  have hs : SmoothOn (fun y => (r y : ℂ)) U := fun x _ => sm x
  have nz : ∀ x ∈ U, (r x : ℂ) ≠ 0 := fun x hx => Complex.ofReal_ne_zero.mpr hx
  suffices w : ∃ Ω : Form X, Ω.HasDeg 2 ∧ restr (le_top : U ≤ ⊤) Ω =
      logCurv (fun y => (r y : ℂ)) hs nz by
    obtain ⟨Ω,dΩ,e⟩ := w
    exact ⟨⟨r,sm,nn,U,fun _ => Iff.rfl,Ω,dΩ,e⟩,rfl⟩
  apply extend_local_form
  intro x
  obtain ⟨f,g,h⟩ := loc x
  obtain ⟨v,sub,opn,hx⟩ := mem_nhds_iff.mp h
  let V : Opens X := ⟨v,opn⟩
  have hg : SmoothOn (fun y => (g y : ℂ)) V := fun y hy => (sub hy).2.1
  have ng : ∀ y ∈ V, (g y : ℂ) ≠ 0 := fun y hy =>
    Complex.ofReal_ne_zero.mpr (sub hy).2.2.1.ne'
  refine ⟨V,hx,logCurv (fun y => (g y : ℂ)) hg ng,logCurv_deg hg ng,?_⟩
  have eq : restr (inf_le_right : U ⊓ V ≤ V) (logCurv _ hg ng) =
      restr (inf_le_left : U ⊓ V ≤ U) (logCurv _ hs nz) := by
    rw [logCurv_restr,logCurv_restr]
    symm
    refine logCurv_transition _ _ _ _ (z := f) (fun y hy => (sub hy.2).1) ?_ ?_
    · intro y hy z
      have q : r y ≠ 0 := hy.1
      exact q (by simpa only [z,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
        using (sub hy.2).2.2.2)
    · intro y hy
      rw [(sub hy.2).2.2.2,Complex.ofReal_mul,Complex.sq_norm,Complex.mul_conj]
  exact fun y hv hu => (restr_eq_restr _ _).mp eq y ⟨hu,hv⟩

#print axioms curvature_of_local
end AbsoluteHodge.Bridge.Disk.Shore
