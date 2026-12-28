module
public import Bridge.ProjectedEscape
public import Bridge.AffineTransfer

/-! Isolate on the original base while doing arithmetic on a larger
marked smooth affine. No étaleness of the projection is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

theorem generators_through (W : Hall) (r : W.A) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → W.A) (i : ι), g i = r ∧ Generates W g := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := W.E) (A := W.A)
  let t := insert r s
  refine ⟨↥t,inferInstance,Subtype.val,⟨r,Finset.mem_insert_self ..⟩,rfl,?_⟩
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_mono
  exact fun a ha => ⟨⟨_,Finset.mem_insert_of_mem ha⟩,rfl⟩

variable {V W : Hall} {Y : QP V.A} (hY : Y.Proj) {p : ℕ}
    (v : qFiber Y (2*(p:ℤ)) V.zero)
    (F : Pass W V)

def fixedAbove : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → W.A) (m : ℕ) (idx : Fin (m+1) → ι)
    (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ), Trail c k γ α →
      ∀ᶠ i in atTop, fixedQ hY v (F.comp (c i).pass)

theorem flat_above {ι : Type} [Fintype ι] {g : ι → W.A} {m : ℕ} {idx : Fin (m+1) → ι}
    (c : ℕ → Couple W g idx)
    (hv : ∀ᶠ i in atTop, fixedQ hY v (F.comp (c i).pass))
    (d : fiber Y (2*(p:ℤ)) V.zero → ℝ) :
    FlatAlong c ((d ∘ measured hY (toComplex v) p) ∘ F.lift) := by
  filter_upwards [hv] with i hi
  intro x y
  obtain ⟨_,_,_,hfin,het,_⟩ := (c i).base.2.facts.faceted
  exact congrArg d (measured_pass hY (toComplex v) (F.comp (c i).pass)
    (shortTests_chart hY _ ((c i).e.D.map (algebraMap ℤ (c i).Z.E))) (fixedQ.complex hY hi) p x y)

set_option maxHeartbeats 520000 in
theorem algebraic_above {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hF : F.Pointed) (hv : complexBetti v.val ∈ (Y.MH (markEval V V.zero)).F p)
    (hiso : isolatedQ hY v) (hf : fixedAbove hY v F)
    (e : fiber Y (2*(p:ℤ)) V.zero ≃ₗ[ℂ] E)
    (hc : Continuous (fun t => e (measured hY (toComplex v) p t))) (r : V.A) :
    IsAlgebraic ℚ (V.a r) := by
  obtain ⟨ι,_,g,i,hi,hg⟩ := generators_through W (F.ψ r)
  have eq : W.a (g i) = V.a r := by
    rw [hi]
    exact congrArg (fun x : V.Pt => x r) hF.anchored
  rw [← eq]
  by_contra hx
  obtain ⟨m,idx,he,c,k,γ,α,ht⟩ := trails hg i hx
  let U : Set V.Mark := {x | complexBetti (markQ hY v x).val ∈
    (Y.MH (markEval V x)).F p → x = V.zero}
  let d := fun w => ‖e w‖
  obtain ⟨x,hx',hne,heq⟩ := projected_accumulates F hF ht 0 (by rwa [he]) (a := r)
    (by rw [he,hi]) (flat_above hY v F c (hf g m idx c k γ α ht) d)
    (U := U) hiso hc.norm.continuousOn
  apply hne
  apply hx'
  rw [← measured_zero_Q]
  change ‖e (measured hY (toComplex v) p x)‖ = ‖e (measured hY (toComplex v) p V.zero)‖ at heq
  rwa [(measured_zero_origin hY v p).mpr hv,map_zero,norm_zero,norm_eq_zero,
    map_eq_zero_iff e e.injective] at heq

end AbsoluteHodge.Bridge.Disk

