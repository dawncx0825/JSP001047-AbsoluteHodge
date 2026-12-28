module
public import Bridge.CuspSNCLocalDerivative

/-! Correct one term of a smooth partition of unity by a global
coboundary. The correction is supported inside a single chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Metric Topology
open Compact Window
set_option maxHeartbeats 3900000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] (P : LogPole X)
    {γ θ : Form X} {I : Type} [Fintype I] {n : ℕ} {e : Chart X (Block I n)}
    (W : Window (blockMotion I n) e) {k : ℤ} {S : Set X}

theorem piece (A : Adapted P γ e) (hp : HasEquation P.r) (hg : γ.HasDeg k)
    (ht : θ.HasDeg 0) (hc : IsClosed S) (hs : S ⊆ W.U) (supp : θ.SupportedIn S) :
    ∃ v : ℝ → Form X, (∀ u, (v u).HasDeg (k-1)) ∧ Small P (fun u => θ * γ + d (v u)) := by
  have obtainOne (u : ℝ) :
      ∃ v : Form X, v.HasDeg (k-1) ∧ v.SupportedIn S ∧
        ∀ (pu : 0 < u) (hu : u ≤ W.δ) y,
          v.EqAt (restr (show W.U ≤ ⊤ from le_top) θ * (W.hom pu hu).K γ) y := by
    by_cases h : 0 < u ∧ u ≤ W.δ
    · obtain ⟨v,d,s,q⟩ := localize hc hs supp ht ((W.hom h.1 h.2).hasDeg_K hg)
      exact ⟨v,d,s,fun _ _ => q⟩
    · exact ⟨0,hasDeg_zero _,fun _ _ => EqAt.refl _ _,fun p l => False.elim (h ⟨p,l⟩)⟩
  choose v dv sv ev using obtainOne
  refine ⟨v,dv,?_⟩
  intro m p x hx h0
  by_cases hS : p x ∈ S
  · have tx : Analytic.Tests W.U p x := ⟨hx,hs hS⟩
    obtain ⟨N,δ,pδ,axis⟩ := small_axis P e hp A.axis (W.sub tx.mem) h0
    obtain ⟨C,pC,hC⟩ := W.K_bound γ tx
    obtain ⟨D,pD,hD⟩ := W.K_bound (d γ) tx
    let L := ‖(d θ).eval p x‖ + 1
    let B := ‖θ.eval p x‖ + 1
    have hL : ∀ᶠ y in 𝓝 x, ‖(d θ).eval p y‖ < L :=
      ((d θ).contDiffAt_eval (Analytic.Tests.top hx)).continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one _))
    have hB : ∀ᶠ y in 𝓝 x, ‖θ.eval p y‖ < B :=
      (θ.contDiffAt_eval (Analytic.Tests.top hx)).continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one _))
    refine ⟨N,min δ W.δ,L*C+B*D,lt_min pδ W.pos,by unfold L B;positivity,?_⟩
    filter_upwards [tx.eventually,hC,hD,hL,hB,hx.continuousAt.eventually axis] with y hy c d' l b h
    intro u pu hu q
    obtain ⟨i,hi⟩ := h u pu (le_min_iff.mp hu).1 q
    have hδ := (le_min_iff.mp hu).2
    rw [local_cancel P W pu hδ A ht (ev u pu hδ) hy hi]
    apply (norm_sub_le _ _).trans
    rw [mul_add,mul_left_comm u L,mul_left_comm u B]
    exact add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul l.le (c u pu hδ) (norm_nonneg _) (by unfold L;positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul b.le (d' u pu hδ) (norm_nonneg _) (by unfold B;positivity)))
  · refine ⟨1,1,0,one_pos,le_rfl,?_⟩
    filter_upwards [hx.continuousAt.eventually (hc.isOpen_compl.eventually_mem hS)] with y hy
    intro u _ _ _
    have z : (d (v u)).ZeroAt (p y) := by
      have h := (hc.isOpen_compl.eventually_mem hy).mono (fun z hz => sv u z hz)
      simpa only [ZeroAt,map_zero] using eqAt_d h trivial trivial
    rw [eval_add,eval_mul,(supp _ hy).eval_eq_zero,z.eval_eq_zero,zero_mul,add_zero,norm_zero,mul_zero]

#print axioms piece
end AbsoluteHodge.Bridge.Disk.Shore.SNC
