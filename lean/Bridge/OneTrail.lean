module
public import Bridge.ProjectedTarget
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs

/- A local extraction test for JSP-001047, adapted from the project's
ProjectedEscape, ProjectedDefect, ProjectedChart and ProjectedTarget.
One sequence per transcendental coordinate, with unboundedly many
fixed levels, suffices. No TateToHodge imports or cross-version casts. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Probe
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open PeriodBounds.GeometricFamilies Disk
open scoped BSD.Common.Analytic
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000
section
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

variable {V : Hall} (F : Pass W V) (hF : F.Pointed)
include hF

theorem frequent_hits (h : Trail c k γ α) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) {a : V.A} (ha : g (idx j) = F.ψ a)
    {d : V.Mark → ℝ}
    (flat : ∃ᶠ n in atTop, ∀ u v, d (F.lift ((c n).pass.lift u)) = d (F.lift ((c n).pass.lift v))) {U : Set V.Mark} (hu : U ∈ 𝓝 V.zero)
    (hd : ContinuousOn d U) :
    ∃ y ∈ U, y ≠ V.zero ∧ d y = d V.zero := by
  have := mark_hausdorff V
  have := mark_compact V
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds V.zero).mem_iff.mp hu
  have hi := mem_interior_iff_mem_nhds.mpr hn
  have hkf : frontier K ⊆ K := frontier_subset_closure.trans_eq hk.isClosed.closure_eq
  have hf := hk.of_isClosed_subset isClosed_frontier hkf
  have hc := (hd.mono (hkf.trans hku))
  have hm := F.lift.continuous.continuousAt.tendsto.comp (trail_limit h)
  rw [hF] at hm
  have lim := (hd.continuousAt hu).tendsto.comp hm
  have hlim : d V.zero ∈ d '' frontier K := by
    by_contra hnot
    have avoid := lim.eventually ((hf.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hnot)
    apply flat
    filter_upwards [projected_boundary F hF h j hx ha hk hi,avoid] with n ht hn
    intro hn'
    obtain ⟨t,ht⟩ := ht
    exact hn ⟨_,ht,hn' t _⟩
  obtain ⟨y,hy,he⟩ := hlim
  refine ⟨y,hku (hkf hy),?_,he⟩
  rintro rfl
  exact hy.2 hi


end

def OneTrail : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (hY : Y.Proj) (d : ℕ), Y.Dim d →
    ∀ (p : ℕ), HasFrame Y (2*(p:ℤ)) → ∀ (v : qFiber Y (2*(p:ℤ)) V.zero),
    complexBetti v.val ∈ (Y.MH (markEval V V.zero)).F p →
    ∀ r : V.A, Transcendental ℚ (V.a r) →
    ∃ (W : Hall) (F : Pass W V), F.Pointed ∧
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → W.A) (m : ℕ) (idx : Fin (m+1) → ι),
    g (idx 0) = F.ψ r ∧
    ∃ (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ), Trail c k γ α ∧
      ∃ᶠ i in atTop, fixedQ hY v (F.comp (c i).pass)

section
variable {V : Hall} {Y : QP V.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {σ : Type} [Fintype σ] (Q : MvPolynomial σ V.E)
    [Algebra (Localization.Away Q) V.A] [IsScalarTower V.E (Localization.Away Q) V.A]
    [Module.Finite (Localization.Away Q) V.A] [Algebra.Etale (Localization.Away Q) V.A]

include Q hd in
theorem isolated_above (fix : OneTrail) {p : ℕ} (fr : HasFrame Y (2*(p:ℤ)))
    (v : qFiber Y (2*(p:ℤ)) V.zero) (hv : complexBetti v.val ∈ (Y.MH (markEval V V.zero)).F p)
    (hi : isolatedQ hY v) : ∀ r : V.A, IsAlgebraic ℚ (V.a r) := by
  have : CompactSpace (Y.space.pt (markEval V V.zero)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  obtain ⟨ι,_,e,_⟩ := real_frame Y (markEval V V.zero) (2*(p:ℤ)) hY

  have hc := continuous_chart hY Q p (toComplex v) e.toLinearMap
  intro r
  by_contra htr
  obtain ⟨W,F,hF,τ,_,g,m,idx,he,c,k,γ,α,ht,hf⟩ := fix V Y hY d hd p fr v hv r htr
  have hx : Transcendental ℚ (W.a (g (idx 0))) := by
    rw [he,show W.a (F.ψ r) = V.a r from congrArg (fun x : V.Pt => x r) hF.anchored]
    exact htr
  let U : Set V.Mark := {x | complexBetti (markQ hY v x).val ∈
    (Y.MH (markEval V x)).F p → x = V.zero}
  let D := fun (x : V.Mark) => ‖e (measured hY (toComplex v) p x)‖
  have hflat : ∃ᶠ j in atTop, ∀ u w,
      D (F.lift ((c j).pass.lift u)) = D (F.lift ((c j).pass.lift w)) := by
    apply hf.mono
    intro j hj x y
    obtain ⟨_,_,_,hfin,het,_⟩ := (c j).base.2.facts.faceted
    exact congrArg (fun w => ‖e w‖) (measured_pass hY (toComplex v) (F.comp (c j).pass)
      (shortTests_chart hY _ ((c j).e.D.map (algebraMap ℤ (c j).Z.E))) (fixedQ.complex hY hj) p x y)
  obtain ⟨x,hx',hne,heq⟩ := frequent_hits F hF ht 0 hx (a := r) he (d := D) hflat
    (U := U) hi hc.norm.continuousOn
  apply hne
  apply hx'
  rw [← measured_zero_Q]
  change ‖e (measured hY (toComplex v) p x)‖ = ‖e (measured hY (toComplex v) p V.zero)‖ at heq
  rwa [(measured_zero_origin hY v p).mpr hv,map_zero,norm_zero,norm_eq_zero,
    map_eq_zero_iff e e.injective] at heq

variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)

include Q in
set_option backward.isDefEq.respectTransparency false in
theorem selected_algebraic (fix : OneTrail) (ρ : Localization.Away f →+* V.A)
    (hZ : Z.Dim d) (s : Localization.Away f →+* ℂ) {J : Finset (Fin n)}
    (e : Selected f s J V ρ) (p : ℕ) (fr : HasFrame (Z.bc ρ) (2*(p:ℤ)))
    (v : (Z.B s ℚ).slice (2*(p:ℤ))) (hv : complexBetti v.val ∈ (Z.MH s).F p)
    (hr : ringRigid h s J p v) : ∀ i, pointCoords f s i ∈ Set.range (algebraMap qbar ℂ) := by
  have hz := projected_zero ρ e
  subst s
  have ht := isolated_above (h.bc ρ) (hZ.bc ρ) Q fix fr v hv (isolated_selected h ρ e p v hr)
  intro i
  rw [← e.1]
  exact ⟨⟨_,mem_algebraicClosure_iff.mpr (ht (ρ (algebraMap _ (Localization.Away f)
    (MvPolynomial.X i))))⟩,rfl⟩

end
section
variable [CohomologyFiberLaws]
set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
theorem isolation_from_one (fix : OneTrail) : DimensionIsolation := by
  intro n f Z h d hd
  apply slice_of_ring
  intro s J hJ p v hv hr
  let : Algebra.Smooth ℚ (Localization.Away f) :=
    Algebra.Smooth.comp ℚ (Parameters n) (Localization.Away f)
  obtain ⟨r,hR,hfr⟩ := hasFrame_local Z h (2*(p:ℤ)) (algebraMap ℚ ℂ) s
  obtain ⟨E,fin,σ,_,Q,x,hx,ρ,hρ,e⟩ := select_coordinates f s J r hR hJ
  let V := affineHall Q x hx
  exact @selected_algebraic V d σ _ Q (Algebra.id (Localization.Away Q))
    (inferInstanceAs (IsScalarTower E (Localization.Away Q) (Localization.Away Q)))
    (inferInstanceAs (Module.Finite (Localization.Away Q) (Localization.Away Q)))
    (inferInstanceAs (Algebra.Etale (Localization.Away Q) (Localization.Away Q)))
    n f Z h fix ρ hd s J e p (hfr ρ hρ) v hv hr

theorem lifts_from_one (fix : OneTrail) : HasLifts :=
  lifts_of_persistence Geo.Mixed.assembled
    (persistence_of_dimensions ObsGeom.dimension_frames (isolation_from_one fix))

theorem absolute_from_one (fix : OneTrail) : JSP001047 :=
  absolute_of_lifts (lifts_from_one fix)


end

theorem oneTrail_suffices (h : OneTrail) : JSP001047 := by
  let := CohomologyFiberLaws.holds
  exact absolute_from_one h

#print axioms oneTrail_suffices
#check oneTrail_suffices
end AbsoluteHodge.Bridge.Probe
