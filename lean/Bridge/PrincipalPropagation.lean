module
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import Bridge.PrincipalDisk
public import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
import all OAI.NumberTheory.Transcendence.Geo.Analytic.DiskPropagation
public import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Countability

/-! A principal chart on the universal cover covers every marking over
its algebraic image. The model of the marked base follows Polarization.Local. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodSystems Set
open PeriodRelations.Adelic.Polarization

open AlgebraicGeometry CategoryTheory in
abbrev museum (H : Hall) : MarkedBase :=
  haveI : Smooth (SFT.aff H.E H.A).π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  { field := H.E
    field_le_qbar := le_algebraicClosure ..
    model := SFT.aff H.E H.A
    geometricallyConnected := by
      rw [Scheme.Hom.geometricallyConnected_iff_an (𝟙 (Sp H.E)) (Sp.pt (algebraMap H.E ℂ))]
      intro p
      have e := p.property
      rw [Scheme.pt.pt_id] at e
      rw [e]
      exact (Sol.ptHomeo _ _).connectedSpace_iff.mp (inferInstance : ConnectedSpace H.Pt)
    quasiProjective := MorphismProperty.of_isPullback ((SFT.aff H.E H.A).cart _).pb
      (IsQuasiProjective.of_affine (SFT.aff H.E H.A).π)
    Cover := H.Mark
    coveringPoint := Sol.ptHomeo _ _ ∘ H.loc
    covering := H.covering.homeomorph_comp _
    surj := (Sol.ptHomeo _ _).surjective.comp H.surjective }

open Analytic Filter Geo.Analytic
open scoped _root_.Topology



local instance plotsJ (J : Hall) : Plots J.Mark := (museum J).plots
local instance manifoldJ (J : Hall) : CManifold J.Mark := (museum J).manifold
variable {H J : Hall} {D : Set ℂ}

private theorem analytic_mark {a : ℂ → (museum J).Cover} (h : HolOn a D) (r : J.A) :
    AnalyticOnNhd ℂ (fun x => J.loc (a x) r) D := by
  intro x hx
  have p := ((museum J).holIsoAt_coveringPoint (a x)).holAt.comp (h hx)
  have pr : HolAt (J.loc ∘ a) x := by
    simpa [museum, Function.comp_def] using (Sol.regAt_ptHomeo_symm _).comp p
  exact ((Sol.regAt_apply _ r).comp pr).analyticAt

private theorem chart_pass (f : Pass H J) (hf : f.Principal) :
    PropagatesAlongHolomorphicDisks (X := (museum J).Cover)
      (fun x => J.loc x ∈ range f.pt → x ∈ range f.lift) := by
  intro D ho hc a ha W big sub holds
  obtain ⟨r,hr⟩ := hf
  let g := fun x => J.loc (a x) r
  let V := {x | J.loc (a x) ∈ range f.pt → a x ∈ range f.lift}
  have seed : Big (V ∩ D) := Big.mono (U := W) big (fun x hx => ⟨holds x hx,sub hx⟩)
  suffices D ⊆ V from fun z hz => this hz
  refine diffuse hc seed (disk_patch ho (analytic_mark (J := J) ha r) ?_ ?_)
  · intro x _ eq h
    rw [hr.range_pt] at h
    exact False.elim (h eq)
  · rintro x y hx ⟨p,hp⟩ _
    have c : Continuous (a ∘ p) := (show ContinuousOn a D from fun z hz =>
      (ha hz).continuousAt.continuousWithinAt).comp_continuous p.continuous (fun t => (hp t).1)
    let q : Path (a x) (a y) := ⟨⟨_,c⟩,congrArg a p.source,congrArg a p.target⟩
    have all (t) : J.loc (q t) ∈ range f.pt := by
      rw [hr.range_pt]
      exact (hp t).2
    apply in_marked_chart f hr.principal q _ all
    exact hx (q.source ▸ all 0)

theorem cove : GeometricPeriods.GermGeometry.Cove where
  covers {H J} f hf := by
    have eq : range f.lift = J.loc ⁻¹' range f.pt := by
      refine Set.ext fun y => ⟨?_,?_⟩
      · rintro ⟨z,rfl⟩
        exact ⟨_,(f.loc_lift z).symm⟩
      · have op : IsOpen (range f.lift) := (f.localHomeo hf.etale).isOpenMap.isOpen_range
        exact PropagatesAlongHolomorphicDisks.of_eventually
          (P := fun x : J.Mark => J.loc x ∈ range f.pt → x ∈ range f.lift) (chart_pass f hf)
          ((op.eventually_mem (mem_range_self H.zero)).mono (fun _ h _ => h)) y
    refine ⟨eq,?_⟩
    obtain ⟨r,hr⟩ := hf
    have cont : PropagatesAlongHolomorphicDisks (X := J.Mark) (fun x => J.loc x r = 0) := by
      intro D o c a ha W hW sub h z hz
      exact Big.identity (V := W) (f := fun s => J.loc (a s) r) (g := fun _ => 0)
        hW sub o c (fun s hs => (analytic_mark (J := J) ha r s hs).restrictScalars)
        analyticOnNhd_const h hz
    intro x
    rw [eq,hr.range_pt]
    by_contra h
    have atX : ∀ᶠ y in 𝓝 x, J.loc y r = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      by_contra h'
      exact hy (subset_closure h')
    have vanish := PropagatesAlongHolomorphicDisks.of_eventually cont atX (f.lift H.zero)
    rw [f.loc_lift] at vanish
    have mem := mem_range_self (f := f.pt) (H.loc H.zero)
    rw [hr.range_pt] at mem
    exact mem vanish

end AbsoluteHodge.Bridge.Disk
