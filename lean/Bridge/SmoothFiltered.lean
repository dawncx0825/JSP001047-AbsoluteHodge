module
public import Bridge.SmoothPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexSm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Setup

/-! The smooth Hodge filtration on cubical cohomology as the image of a
filtered de Rham sheaf in the common topological-site model. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X] (C : Scene X) (p i : ℤ)

theorem step_iff (v : (Sing.Betti X ℂ).slice i) :
    v.val ∈ C.step p ↔ ∃ x : (C.dRF p).dg.Hi i,
      C.per.slice i ((C.dRF p).ι.Hi i x) = v := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, e⟩
    refine ⟨⟨_, (C.dRF p).dg.H.deg_part i x⟩, Subtype.ext ?_⟩
    change C.per ((C.dRF p).ι.H ((C.dRF p).dg.H.part i x)) = v.val
    rw [← DG.Hom.part_apply₀, ← DG.Hom.part_apply₀, e, (DG.mem_slice.mp v.property).eq]
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.val, rfl⟩, rfl⟩

def filteredEquiv :
    (C.dRF p).dg.Hi i ≃+ (degreeSheaf (C.F p).sheaf).Rsections.H i :=
  (AddEquiv.ofBijective _ ((DG.Hom.qi_iff_Hi _).mp (C.dRFToRΓ_qi p) i)).trans
    (derived (C.F p).sheaf i)

theorem filtered_eq (x : (C.dRF p).dg.Hi i) :
    (degreeHom (C.F p).ι).rg.H i (filteredEquiv C p i x) =
      derived C.deRham i (C.dRToRΓ.Hi i ((C.dRF p).ι.Hi i x)) := by
  change (degreeHom (C.F p).ι).rg.H i (derived _ i ((C.dRFToRΓ p).Hi i x)) = _
  rw [← derived_natural]
  exact congrArg (derived C.deRham i)
    (Subtype.ext (DG.Hom.H_comm (fun a => C.dRFToRΓ_ι p a) x.val))

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

theorem filtered_period (x : (C.dRF p).dg.Hi i) :
    (degreeHom (C.F p).ι).rg.H i (filteredEquiv C p i x) =
      (unit C.toStage).rg.H i
        (Cubical.equiv X ℂ i (C.per.slice i ((C.dRF p).ι.Hi i x))) := by
  rw [filtered_eq, forms_eq, period_eq]

/-- Membership criterion in the old Godement model. It uses no compactness
or Kähler hypothesis. -/
theorem mem_step_iff (v : (Sing.Betti X ℂ).slice i) :
    v.val ∈ C.step p ↔ ∃ y : (degreeSheaf (C.F p).sheaf).Rsections.H i,
      (degreeHom (C.F p).ι).rg.H i y =
        (unit C.toStage).rg.H i (Cubical.equiv X ℂ i v) := by
  rw [step_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, filtered_period C p i x⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (filteredEquiv C p i).surjective y
    rw [filtered_period] at hy
    exact ⟨x, (Cubical.equiv X ℂ i).injective (((unit_qiso C.toStage).rg i).injective hy)⟩

end AbsoluteHodge.Bridge.SmoothPeriod
