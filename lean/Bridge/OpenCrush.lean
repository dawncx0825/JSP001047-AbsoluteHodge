module
public import Bridge.OpenPress
public import Bridge.OpenFace
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Global simultaneous compression. While processing a single component
each local map fixes it pointwise. Subsequent components require only
setwise preservation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic
set_option maxHeartbeats 1600000
attribute [local instance] IsProjective.isProper
variable {Y ι : Type} [TopologicalSpace Y] [Plots Y]
    {B : ι → Set Y} {V : Set Y}

theorem Preserves.comp {f g : Y → Y} (hf : Preserves B V f) (hg : Preserves B V g) :
    Preserves B V (f ∘ g) := by
  refine ⟨fun z => (hf.sm _).comp (hg.sm _),hf.stay.comp hg.stay,?_,
    fun j => (hf.axes j).comp (hg.axes j)⟩
  intro z hz
  filter_upwards [hg.outside z hz,hf.outside z hz] with y hy he
  exact (congrArg f hy).trans he

theorem Preserves.identity : Preserves B V id :=
  ⟨fun _ => regAt_id,mapsTo_id _,fun _ _ => EventuallyEq.rfl,fun _ => mapsTo_id _⟩

theorem press_component (i : ι) (c : IsCompact (B i))
    (h : ∀ z ∈ B i, ∃ f, Preserves B V f ∧ EqOn f id (B i) ∧ ∀ᶠ y in 𝓝 z, f y ∈ B i) :
    ∃ f, Preserves B V f ∧ ∀ z ∈ B i, ∀ᶠ y in 𝓝 z, f y ∈ B i := by
  classical
  choose f hf fix hit using fun z : B i => h z z.prop
  let U := fun z => interior (f z ⁻¹' B i)
  obtain ⟨J,hJ⟩ := c.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hit ⟨z,hz⟩)⟩)
  have aux (L : Finset (B i)) :
      ∃ g, Preserves B V g ∧ ∀ z, (∃ j ∈ L, z ∈ U j) → z ∈ B i →
        ∀ᶠ y in 𝓝 z, g y ∈ B i := by
    induction L using Finset.induction_on with
    | empty => exact ⟨id,.identity,fun _ ⟨_,h,_⟩ => (Finset.notMem_empty _ h).elim⟩
    | @insert j L _ ih =>
      obtain ⟨g,hg,eg⟩ := ih
      refine ⟨g ∘ f j,hg.comp (hf j),?_⟩
      rintro z ⟨l,hl,hu⟩ hz
      rcases Finset.mem_insert.mp hl with rfl | hL
      · exact (isOpen_interior.eventually_mem hu).mono
          (fun y hy => hg.axes i (show y ∈ f l ⁻¹' B i from interior_subset hy))
      · have a : Tendsto (f j) (𝓝 z) (𝓝 z) := by
          simpa only [fix j hz,id_eq] using ((hf j).sm z).continuousAt.tendsto
        exact a.eventually (eg z ⟨l,hL,hu⟩ hz)
  obtain ⟨g,hg,eg⟩ := aux J
  refine ⟨g,hg,fun z hz => eg z ?_ hz⟩
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (hJ hz)
  exact ⟨j,hj,hzj⟩

theorem press_family (h : ∀ i, ∃ f, Preserves B V f ∧ ∀ z ∈ B i,
      ∀ᶠ y in 𝓝 z, f y ∈ B i) (L : Finset ι) :
    ∃ f, Preserves B V f ∧ ∀ i ∈ L, ∀ z ∈ B i, ∀ᶠ y in 𝓝 z, f y ∈ B i := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨id,.identity,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j L _ ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨f,hf,ef⟩ := h j
    refine ⟨f ∘ g,hf.comp hg,?_⟩
    intro i hi z hz
    rcases Finset.mem_insert.mp hi with rfl|hL
    · exact (hg.sm z).continuousAt.eventually (ef _ (hg.axes _ hz))
    · exact (eg i hL z hz).mono fun _ hy => hf.axes i hy

variable [LinearOrder ι] [Fintype ι] {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) (s : S.pt ℂ)
set_option quotPrecheck false
local notation "A" => (X.obj Cube.empty).pt s
local notation "B₀" => components (X := X.obj Cube.empty) s D

include h hs hp
theorem press_cube {U : Set (A)} (op : IsOpen U) (sub : ∀ i, (B₀) i ⊆ U) :
    ∃ f, Preserves (B₀) U f ∧ ∀ a, ∀ z ∈ range (leg X s a),
      ∀ᶠ y in 𝓝 z, f y ∈ range (leg X s a) := by
  have c (i : ι) : IsCompact ((B₀) i) := by
    have eq : (B₀) i = range (leg X s (Cube.one i)) := by
      ext y
      rw [in_leg h]
      simp [components]
    rw [eq]
    have pr := h.projective hp (Cube.one i)
    let := (X.obj (Cube.one i)).π.compactSpace_an s
    exact isCompact_range (leg _ _ _).continuous
  have hi (i : ι) : ∃ f, Preserves (B₀) U f ∧ ∀ z ∈ (B₀) i, ∀ᶠ y in 𝓝 z, f y ∈ (B₀) i :=
    press_component i (c i) (fun z hz => press_one hs op z (sub i hz) i hz)
  obtain ⟨f,hf,ef⟩ := press_family hi Finset.univ
  refine ⟨f,hf,?_⟩
  intro a z hz
  have w : ∀ᶠ y in 𝓝 z, ∀ i : a.unop, f y ∈ (B₀) i :=
    eventually_all.mpr fun i => ef i (Finset.mem_univ _) z ((in_leg h s a z).mp hz i i.prop)
  exact w.mono fun y hy => (in_leg h s a _).mpr fun i hi => hy ⟨i,hi⟩

#print axioms press_cube
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
