module
public import Bridge.Points
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-! Holomorphic plots in the two analytifications of a smooth projective scheme. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence.Analytic

variable {R : Type} [CommRing R] (X : SchFT R) (hs : Smooth X.π) (hp : IsProjective X.π)
    (f : R →+* ℂ)
local notation "Z" => asQP X hs hp
local notation "e" => asQPHomeo X hs hp f

theorem chart_open (c : (asSch X).AffChart) : IsOpenImmersion c.pt.left := by
  have eq : (asSch X).probe c.pt ≫ (asSchIso X).hom.left = c.pt.left :=
    congrArg (fun u => u.left)
      (Sch.compareModel_app (asSch X).model (originalModel X) c.a c.pt)
  have := asSchIso_left X
  rw [← eq]
  infer_instance

theorem chart_eval (c : (asSch X).AffChart) (u : (Sch.spec c.a).pt f) :
    c.pt.left.pt (Sp.pt u.val) = (asSchPt X f (c.hom.app f u)).val := rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Plots E] [IsHolModel E]
    {p : E → (asQP X hs hp).space.pt f} {a : E}

theorem asQPHomeo_plot (h : (Salon E).HolAt ((Z).scene f) p a) :
    HolAt ((e) ∘ p) a := by
  obtain ⟨c,hc⟩ := (Z).space.exists_affChart_contains (p a)
  have hU := ((c.analyticPtAt_iff hc).mp ((Z).space.holAt_iff_analytic.mp h)).1
  obtain ⟨v,hv⟩ := Sch.exists_eventually_lift
    (hU.mono fun t ht => (c.contains_iff_range _).mp ht)
  have hg : HolAt (fun t => Sp.pt (v t).val) a := by
    apply Sp.regAt_pt_iff.mpr
    apply regAt_pi'.mpr
    filter_upwards [hU, h.eventually, eventually_eventually_nhds.mpr hv] with t ht hh he
    intro s
    have hcoord := ((Z).space.holAt_iff_analytic.mp hh).coord c ht s
    apply holAt_iff.mpr (hcoord.congr _)
    filter_upwards [he] with w hw
    rw [← hw, c.coord_app]
  apply regAt_subtype.mpr
  apply ((c.pt.left.regAt_pt _).comp hg).congr
  filter_upwards [hv] with t ht
  exact (chart_eval X f c (v t)).trans (congrArg (fun u => (asSchPt X f u).val) ht)

theorem asQPHomeo_plot_inv (h : HolAt ((e) ∘ p) a) :
    (Salon E).HolAt ((Z).scene f) p a := by
  obtain ⟨c,hc⟩ := (Z).space.exists_affChart_contains (p a)
  have hc' : ContinuousAt p a := by
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
      (e).symm.continuous.continuousAt.comp h.continuousAt
  have hU := ((c.continuousAt_iff hc).mp hc').1
  obtain ⟨v,hv⟩ := Sch.exists_eventually_lift
    (hU.mono fun t ht => (c.contains_iff_range _).mp ht)
  have := chart_open X c
  have hg : HolAt (fun t => Sp.pt (v t).val) a := by
    apply c.pt.left.regAt_pt_comp_iff.mp
    apply (regAt_subtype.mp h).congr
    filter_upwards [hv] with t ht
    exact ((chart_eval X f c (v t)).trans (congrArg (fun u => (asSchPt X f u).val) ht)).symm
  apply (Z).space.holAt_iff_analytic.mpr
  apply (c.analyticPtAt_iff hc).mpr
  refine ⟨hU, fun s => ?_⟩
  have hs' := ((Sp.regAt_pt_iff.mp hg).apply s).analyticAt
  apply hs'.congr
  filter_upwards [hv] with t ht
  rw [← ht, c.coord_app]

end

theorem asQPHomeo_holAt {x : (Z).pt f} {u : X.pt (Sp.pt f) → ℂ} (h : HolAt u ((e) x)) :
    ((Z).scene f).HolAt (Salon ℂ) (u ∘ (e)) x := by
  apply Scene.holAt_iff_plots.mpr
  rintro E _ _ _ p a rfl hp'
  let := FiniteDimensional.complete ℂ E
  let := Plots.ofComplex E
  let : IsHolModel E := isHolModel_ofComplex E
  have hg := asQPHomeo_plot X hs hp f hp'
  exact Scene.holAt_salon_iff.mpr (RegAt.comp (f := (e) ∘ p) h hg).analyticAt


/-- Coordinates of every affine chart, viewed on the original complex points. -/
theorem asQPHomeo_coord (c : (asSch X).AffChart) {y : X.pt (Sp.pt f)}
    (hy : c.contains ((e).symm y)) (s : c.S) :
    HolAt (fun z => c.coord s ((e).symm z)) y := by
  have hU := ((c.continuousAt_iff hy).mp (e).symm.continuous.continuousAt).1
  obtain ⟨v,hv⟩ := Sch.exists_eventually_lift
    (hU.mono fun t ht => (c.contains_iff_range _).mp ht)
  have := chart_open X c
  have hg : HolAt (fun t => Sp.pt (v t).val) y := by
    apply c.pt.left.regAt_pt_comp_iff.mp
    apply regAt_subtype_val.congr
    filter_upwards [hv] with t ht
    rw [chart_eval X f c]
    change t.val = ((e) (c.hom.app f (v t))).val
    rw [ht, Homeomorph.apply_symm_apply]
  apply ((Sp.regAt_pt_iff.mp hg).apply s).congr
  filter_upwards [hv] with t ht
  rw [← ht, c.coord_app]

/- Étale charts give old holomorphic charts, including holomorphic inverses. -/
include hs hp in
theorem fiber_cManifold : CManifold (X.pt (Sp.pt f)) := by
  constructor
  intro y
  obtain ⟨c,n,v,hc,het⟩ := (Z).space.exists_etale_chart ((e).symm y)
  obtain ⟨d,hd,he,hu,ha⟩ := c.exists_chart v hc
  refine ⟨n, ⟨(e).symm.toOpenPartialHomeomorph.trans d, ?_, ?_⟩, Set.mem_univ _, hd⟩
  · intro z hz
    change HolAt ((⇑d) ∘ (e).symm) z
    rw [he]
    exact regAt_pi.mpr (fun i => asQPHomeo_coord X hs hp f c (hu _ hz.2) (v i))
  · intro z hz
    exact asQPHomeo_plot X hs hp f
      ((Z).space.holAt_iff_analytic.mpr (ha.symm_analyticPtAt hz.1))

theorem asQPHomeo_holAt_iff {x : (Z).pt f} {u : X.pt (Sp.pt f) → ℂ} :
    ((Z).scene f).HolAt (Salon ℂ) (u ∘ (e)) x ↔ HolAt u ((e) x) := by
  refine ⟨fun h => ?_, asQPHomeo_holAt X hs hp f⟩
  obtain ⟨_,d,hd⟩ := (fiber_cManifold X hs hp f).exists_dim ((e) x)
  have hu : HolAt ((e) ∘ ((e).symm ∘ d.symm)) (d ((e) x)) := by
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
      d.symm_regAt (d.map_source hd)
  have hv := asQPHomeo_plot_inv X hs hp f hu
  have he : ((e).symm ∘ d.symm) (d ((e) x)) = x := by
    rw [Function.comp_apply, d.left_inv hd, Homeomorph.symm_apply_apply]
  have hw := Scene.holAt_salon_iff.mp (hv.trans_of_eq h he)
  have hw' : HolAt (u ∘ d.symm) (d ((e) x)) := by
    apply holAt_iff.mpr
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hw
  have hw'' := (d.symm.regAt_comp_iff le_rfl (d.map_source hd)).mp hw'
  rwa [d.left_inv hd] at hw''

end AbsoluteHodge.Bridge
