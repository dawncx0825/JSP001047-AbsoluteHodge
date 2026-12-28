module
public import Bridge.OpenFace
public import Bridge.OpenPull
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Smooth extensions of filtered or unfiltered forms on a face of
the SNC cube, preserving arbitrary specified zero restrictions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open TopologicalSpace (Opens)
open OAI.NumberTheory.Transcendence Analytic Form
set_option maxHeartbeats 2200000
attribute [local instance] IsProjective.isProper
variable {ι : Type} [LinearOrder ι] {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) (s : S.pt ℂ)

theorem smooth_edge (X : Cube ι ⥤ SFT S) (a : Cube ι) (i : ι) (z) :
    SmoothAt (edge X s a i) z :=
  (X.map (step a i)).hom.regAt_an (X.map (step a i)).over z

def along (X : Cube ι ⥤ SFT S) (s : S.pt ℂ) (a : Cube ι) (i : ι) :=
  pullGlobal (edge X s a i) (smooth_edge s X a i)

include h hs hp
theorem lift_forms (a : Cube ι) (i : ι) {p q : ℤ}
    (β : Form ((X.obj (more a i)).pt s)) (db : β.HasDeg q) (fb : β.IsFil p)
    (J : Finset ι) (zero : ∀ j ∈ J, j ∉ a.unop → along X s (more a i) j β = 0) :
    ∃ α : Form ((X.obj a).pt s), α.HasDeg q ∧ α.IsFil p ∧ along X s a i α = β ∧
      ∀ j ∈ J, j ∉ a.unop → along X s a j α = 0 := by
  have sm := h.smooth hs a
  have pr := h.projective hp a
  have py := h.projective hp (more a i)
  have sy := h.smooth hs (more a i)
  have : CompactSpace ((X.obj (more a i)).pt s) :=
    (X.obj (more a i)).π.compactSpace_an s
  let P := fun α : Form ((X.obj a).pt s) => ∀ j ∈ J, j ∉ a.unop → along X s a j α = 0
  have combine (u v w : Form ((X.obj a).pt s)) (hu : P u) (hv : P v) : P (u + w * v) := by
    intro j hj hj'
    rw [map_add,map_mul,hu j hj hj',hv j hj hj',mul_zero,add_zero]
  suffices ∃ α : Form ((X.obj a).pt s), α.HasDeg q ∧ α.IsFil p ∧ P α ∧ along X s a i α = β by
    obtain ⟨α,da,fa,pa,ea⟩ := this
    exact ⟨α,da,fa,ea,pa⟩
  apply Patch.cover (hf := smooth_edge s X a i) (fun _ _ _ => map_zero _) combine
  intro z
  obtain ⟨U,hu,r,hr,left,hit⟩ := retract_face h hs s a i z
  have m : (U : Set _) ∈ 𝓝ˢ ({edge X s a i z} : Set _) :=
    U.isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr hu)
  obtain ⟨θ,dt,one,k,sub,hk,st⟩ := cutoff_form isCompact_singleton m
  obtain ⟨α,da,fa,A⟩ := local_form hr db fb hk.isClosed sub st dt
  let V := {w | ∀ᶠ y in 𝓝 (edge X s a i w), θ.EqAt (1 : Form _) y}
  refine ⟨V,isOpen_iff_mem_nhds.mpr (fun w hw => (edge X s a i).continuous.continuousAt.preimage_mem_nhds
    (eventually_eventually_nhds.mpr hw)),eventually_nhdsSet_iff_forall.mp one _ rfl,
    θ,α,dt,da,fa,?_,A.on_main (smooth_edge s X a i) left,fun _ e => e.self_of_nhds⟩
  intro j hj hj'
  have sj := h.smooth hs (more (more a i) j)
  have cj := h.closed (step (more a i) j)
  have he : HolEmbedding (edge X s (more a i) j) :=
    (X.map (step (more a i) j)).hom.holEmbedding_an (X.map (step (more a i) j)).over
  exact A.on_other (smooth_edge s X a j) he (zero j hj hj') (hit j)

#print axioms lift_forms
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
