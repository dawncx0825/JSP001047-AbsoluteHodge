module
public import Bridge.DefectDiskBound
public import Bridge.DefectContinuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Variation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames

/-! A family of flags is continuous at a point if all nearby flags can be
reached by short horizontal disks with a common polarization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer.BSD VHS P6.PoGeo
open Set Filter Topology Matrix Metric
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A]
local notation "M" => Matrix ι ι ℂ
variable {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : A → Fil ι} {z : A}

theorem lifts_of_frames {g : A → M} (hg : ContinuousAt g z)
    (h : ∀ᶠ t in 𝓝 z, Frames w (F t) (g t)) (j : ℤ) : liftsAt (fun t => F t j) z := by
  intro v hv
  let u := (g z)⁻¹ *ᵥ v
  have hz := h.self_of_nhds
  refine ⟨fun t => g t *ᵥ u,mat_mulVec_inv hz.isUnit v,?_,?_⟩
  · exact tendsto_mulVec hg.tendsto tendsto_const_nhds
  · exact h.mono fun t ht => ht.mulVec_mem_iff.mpr (hz.mem_iff.mp hv)

theorem lifts_of_disks (hz : Polar w B (F z)) {r : A → ℝ} (hr : Tendsto r (𝓝 z) (𝓝 0))
    (h : ∀ᶠ t in 𝓝 z, 0 ≤ r t ∧ r t ≤ 1 ∧ ∃ f : ℂ → Fil ι,
      f 0 = F z ∧ f (r t) = F t ∧ ∀ u ∈ ball (0:ℂ) 3, GoodAt w B f u)
    (j : ℤ) : liftsAt (fun t => F t j) z := by
  obtain ⟨g,hg⟩ := hz
  obtain ⟨n,hn⟩ := travel_disk w
  have hx : ∀ᶠ t in 𝓝 z, ∃ a : M, Ortho w B (F t) (g * a) ∧ 1 + ‖a - 1‖ ≤ (1+r t)^n := by
    filter_upwards [h] with t ht
    obtain ⟨h0,h1,f,hf,he,hg'⟩ := ht
    rw [← he]
    exact hn hg' h0 h1 (hf.symm ▸ hg)
  classical
  let P (t) (a : M) := Ortho w B (F t) (g * a) ∧ 1 + ‖a - 1‖ ≤ (1+r t)^n
  let c (t) := Classical.epsilon (P t)
  have hc : ∀ᶠ t in 𝓝 z, P t (c t) := hx.mono fun _ ht => Classical.epsilon_spec ht
  have lim : Tendsto c (𝓝 z) (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht : Tendsto (fun t => (1 + r t)^n - 1) (𝓝 z) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hr |>.pow n).sub (tendsto_const_nhds (x := (1:ℝ)))
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hc.mono fun t ht => by linarith [ht.2]) ht
  have ec : c z = 1 := tendsto_nhds_unique (tendsto_pure_nhds c z) (lim.mono_left (pure_le_nhds z))
  have cont : ContinuousAt (fun t => g * c t) z := by
    have ci : ContinuousAt c z := by unfold ContinuousAt; rwa [ec]
    exact continuousAt_const.mul ci
  exact lifts_of_frames cont (hc.mono fun _ ht => ht.1.toFrames) j

end AbsoluteHodge.Bridge.Disk
