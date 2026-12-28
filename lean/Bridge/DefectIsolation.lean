module
public import Bridge.DefectPanel

/-! On a fixed Hall, an isolated rational Hodge class has algebraic
coordinates once its geometric monodromy is trivial on the selected
components and its projected vector is continuous. A sound realization
in one marked panel supplies the continuity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} [Fintype ι] {g : ι → W.A} {p : ℕ}
    (v : qFiber Y (2*(p:ℤ)) W.zero)

def isolatedQ : Prop :=
  ∀ᶠ x in 𝓝 W.zero, complexBetti (markQ hY v x).val ∈ (Y.MH (markEval W x)).F p → x = W.zero

def trailFixedQ (g : ι → W.A) : Prop :=
  ∀ (m : ℕ) (idx : Fin (m+1) → ι)
    (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ), Trail c k γ α →
      ∀ᶠ i in atTop, fixedQ hY v (c i).pass

theorem algebraic_from_generators (hg : Generates W g)
    (ha : ∀ i, IsAlgebraic ℚ (W.a (g i))) (r : W.A) : IsAlgebraic ℚ (W.a r) := by
  have hr : r ∈ Algebra.adjoin W.E (Set.range g) := hg.ge (Algebra.mem_top ..)
  induction hr using Algebra.adjoin_induction with
  | mem b hb => obtain ⟨i,rfl⟩ := hb; exact ha i
  | algebraMap c =>
    rw [Sol.commutes]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom W.E.val
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

omit [FiniteDimensional ℂ E] in
theorem isolated_total (hg : Generates W g)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hiso : isolatedQ hY v) (hf : trailFixedQ hY v g)
    (e : fiber Y (2*(p:ℤ)) W.zero ≃ₗ[ℂ] E)
    (hc : Continuous (fun t => e (measured hY (toComplex v) p t))) :
    ∀ r : W.A, IsAlgebraic ℚ (W.a r) := by
  apply algebraic_from_generators hg
  intro i
  let U : Set W.Mark := {x | complexBetti (markQ hY v x).val ∈
    (Y.MH (markEval W x)).F p → x = W.zero}
  apply isolated_algebraic hg i (U := U) hiso
  intro m idx _ c k γ α ht
  let d := fun w => ‖e w‖
  refine ⟨_,hc.norm.continuousOn,flatAlong_of_fixedQ hY c v (hf m idx c k γ α ht) p d,?_⟩
  intro x hx he
  apply hx
  rw [← measured_zero_Q]
  change ‖e (measured hY (toComplex v) p x)‖ = ‖e (measured hY (toComplex v) p W.zero)‖ at he
  rwa [(measured_zero_origin hY v p).mpr hv,map_zero,norm_zero,norm_eq_zero,
    map_eq_zero_iff e e.injective] at he

theorem isolated_panel (hg : Generates W g)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hiso : isolatedQ hY v) (hf : trailFixedQ hY v g)
    (e : fiber Y (2*(p:ℤ)) W.zero ≃ₗ[ℂ] E)
    {ℓ : ℕ} [Fact ℓ.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : Panel ℓ W I} (hV : V.Sound) (L : (I → ℂ) →ₗ[ℂ] E)
    (hF : ∀ t j, markedF hY e j t = ((V.fiber t).F j).map L) :
    ∀ r : W.A, IsAlgebraic ℚ (W.a r) :=
  isolated_total hY v hg hv hiso hf e (measured_continuous hY e _ _ hV L hF)

end AbsoluteHodge.Bridge.Disk
