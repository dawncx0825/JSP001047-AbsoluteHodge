module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Capacity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryFlux

/-! A logarithmic dipole on the compactifying sphere, including the chart
at infinity. Its pullback is a barrier for the scalar filling of two fibres. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Dipole
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open SurfaceMetric SurfaceEnergy Set Filter Topology Metric InnerProductSpace

def potential (a b : ℂ) (x : OnePoint ℂ) : ℝ :=
  x.elim 0 (fun z => Real.log ‖z-a‖ - Real.log ‖z-b‖)

lemma at_land (a b z : ℂ) : potential a b (Sail.land z) =
    Real.log ‖z-a‖ - Real.log ‖z-b‖ := rfl

lemma at_sea (a b : ℂ) {z : ℂ} (ha : 1 - a*z ≠ 0) (hb : 1 - b*z ≠ 0) :
    potential a b (Sail.sea z) = Real.log ‖1-a*z‖ - Real.log ‖1-b*z‖ := by
  by_cases hz : z = 0
  · subst z
    rw [Sail.sea_zero]
    simp [potential]
  rw [Sail.sea_apply,Sail.invert_coe hz,←Sail.land_apply,at_land,
    show z⁻¹-a = (1-a*z)/z by field_simp,
    show z⁻¹-b = (1-b*z)/z by field_simp,norm_div,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hz),
    Real.log_div (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hz)]
  ring

theorem potential_sh (a b : ℂ) :
    SH (potential a b) {x | x ≠ OnePoint.some a ∧ x ≠ OnePoint.some b} := by
  intro c
  apply OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd
  intro z hz
  obtain ⟨hc,ha,hb⟩ := hz
  cases h : c z with
  | coe w =>
    have hm : c z ∈ Sail.land.target := by simp [h]
    let u := Sail.land.symm ∘ c
    have hu : AnalyticAt ℂ u z :=
      holAt_iff_analyticAt.mp ((Sail.land.hol_symm hm).comp _ (c.hol hc))
    have e : Sail.land (u z) = c z := Sail.land.right_inv hm
    refine (harmonicAt_congr_nhds ?_).mpr
      (((hu.sub analyticAt_const).harmonicAt_log_norm
        (show u z - a ≠ 0 from sub_ne_zero.mpr (fun h => ha (e.symm.trans (congrArg Sail.land h))))).sub
        ((hu.sub analyticAt_const).harmonicAt_log_norm
          (show u z - b ≠ 0 from sub_ne_zero.mpr (fun h => hb (e.symm.trans (congrArg Sail.land h))))))
    filter_upwards [(c.continuousAt hc).eventually (Sail.land.open_target.eventually_mem hm)] with v hv
    exact (congrArg (potential a b) (Sail.land.right_inv hv).symm).trans (at_land ..)
  | infty =>
    have hm : c z ∈ Sail.sea.target := by simp [h]
    let u := Sail.sea.symm ∘ c
    have hu : AnalyticAt ℂ u z :=
      holAt_iff_analyticAt.mp ((Sail.sea.hol_symm hm).comp _ (c.hol hc))
    have e : u z = 0 := by
      unfold u
      rw [Function.comp_apply,h,← Sail.sea_zero]
      exact Sail.sea.left_inv (by simp)
    have simple (a : ℂ) : AnalyticAt ℂ (fun t => 1-a*u t) z :=
      analyticAt_const.sub (analyticAt_const.mul hu)
    refine (harmonicAt_congr_nhds ?_).mpr
      (((simple a).harmonicAt_log_norm (by simp [e])).sub
        ((simple b).harmonicAt_log_norm (by simp [e])))
    filter_upwards [(c.continuousAt hc).eventually (Sail.sea.open_target.eventually_mem hm),
      (simple a).continuousAt.eventually_ne (show 1 - a*u z ≠ 0 by simp [e]),
      (simple b).continuousAt.eventually_ne (show 1 - b*u z ≠ 0 by simp [e])] with v hv h1 h2
    exact (congrArg (potential a b) (Sail.sea.right_inv hv).symm).trans (at_sea a b h1 h2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {ι : Type} [Finite ι] {P : ι → Port S} {a : ι → ℝ} {f v : S → ℝ} {b d : ℝ}

lemma barrier (hp : Legal P) (hf : Filled P a f) (hv : SH v (sea P))
    (hb : ∀ i z, v ((P i).read 0 z) + b ≤ d * a i)
    {x} (hx : x ∈ sea P) (hy : x ∈ bay P) : v x + b ≤ d * f x := by
  let g y := v y + b - d * f y
  have hh : SH g (ocean P) := ((hv.mono ocean_subset_sea).add (SH.const b)).sub
    (hf.weakHarmonic.mul d)
  apply sub_nonpos.mp
  obtain ⟨i,hi⟩ := hy
  refine le_of_plateau (f := g) hp.isClosed_sea.isCompact
    ((hv.continuousOn.add continuousOn_const).sub
      (continuousOn_const.mul hf.continuous.continuousOn)) hx ?_
    ⟨_,hi,fun h => False.elim (mem_sea.mp h i (P i).center_mem_core)⟩
  intro y _ h hpos
  have ho : y ∈ ocean P := by
    apply mem_ocean.mpr
    intro j hj
    obtain ⟨z,rfl⟩ := (show y ∈ range ((P j).read 0) by
      rw [← (hp.sound j).rim]
      exact ⟨hj,mem_sea.mp h j⟩)
    apply hpos.not_ge
    unfold g
    rw [hf.eq j hj]
    exact sub_nonpos.mpr (hb j z)
  exact ⟨interior_maximal ocean_subset_sea hp.isOpen_ocean ho,
    hh.of_localMax (hp.isOpen_ocean.interior_eq.symm ▸ ho)⟩

end AbsoluteHodge.Bridge.K1.Dipole
