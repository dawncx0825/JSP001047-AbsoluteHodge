module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-! Use the selected component as an anchored affine base without changing
its constants or its coordinate algebra. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}

/-- The anchor is free to be any complex lift. The rational structure
is the composite through the original coefficient field. -/
def skinHall (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) : Hall where
  E := S.E
  A := S.Z.A
  rat := ((algebraMap S.E S.Z.A).comp (algebraMap ℚ S.E)).toAlgebra
  geometric := S.Z.face.geometric
  a := Sol.equivAlgHom.symm y

theorem skinHall_E (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) : (skinHall S y).E = S.E := rfl
theorem skinHall_A (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) : (skinHall S y).A = S.Z.A := rfl

def skinPt (S : Skin ℂ e) (y y' : S.Z.A →ₐ[S.E] ℂ) : (skinHall S y).Pt :=
  Sol.equivAlgHom.symm y'

@[simp] theorem skinPt_apply (S : Skin ℂ e) (y y' : S.Z.A →ₐ[S.E] ℂ) (x : S.Z.A) :
    skinPt S y y' x = y' x := rfl

@[simp] theorem skinPt_ringHom (S : Skin ℂ e) (y y' : S.Z.A →ₐ[S.E] ℂ) :
    (skinPt S y y').toRingHom = y'.toRingHom := rfl

@[simp] theorem skinHall_anchor (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) :
    (skinHall S y).a = skinPt S y y := rfl

@[simp] theorem skinPt_algHom (S : Skin ℂ e) (y y' : S.Z.A →ₐ[S.E] ℂ) :
    Sol.equivAlgHom (skinPt S y y') = y' := rfl

variable {W : Hall} {g : ι → W.A}

def skinHom (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (hle : W.E ≤ S.E) (f : W.A →+* S.Z.A)
    (hcomm : ∀ r : W.E, f (algebraMap W.E W.A r) =
      algebraMap S.E S.Z.A (IntermediateField.inclusion hle r)) :
    Hom (skinHall S y) W := ⟨f,hle,hcomm⟩

@[simp] theorem skinHom_pt (S : Skin ℂ e) (y y' : S.Z.A →ₐ[S.E] ℂ)
    (hle : W.E ≤ S.E) (f : W.A →+* S.Z.A)
    (hcomm : ∀ r : W.E, f (algebraMap W.E W.A r) =
      algebraMap S.E S.Z.A (IntermediateField.inclusion hle r)) (x : W.A) :
    (skinHom S y hle f hcomm).pt (skinPt S y y') x = y' (f x) := rfl

theorem hall_component (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) (hI : Complex.I ∈ S.E)
    (hle : W.E ≤ S.E) (f : W.A →+* S.Z.A) (hf : f ∘ g = S.Z.b)
    (hcomm : ∀ r : W.E, f (algebraMap W.E W.A r) =
      algebraMap S.E S.Z.A (IntermediateField.inclusion hle r)) :
    ∃ u : Hom (skinHall S y) W, u.ψ = f ∧ BaseComponent g e u := by
  refine ⟨skinHom S y hle f hcomm,rfl,hI,?_⟩
  change e.Face S.E (f ∘ g)
  rw [hf]
  exact S.Z.face

variable [Fintype σ] {x : ι → ℂ} {K err : ℝ}

/-- The chosen analytic section becomes an unmarked disk on this base. -/
def skinDisk (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) (L : ArchSheet S x K err) :
    Disk (skinHall S y) σ where
  center := x ∘ idx
  r := Real.exp (-K)
  pos := Real.exp_pos _
  pt z := skinPt S y (L.point z)
  holo := L.holo

@[simp] theorem skinDisk_apply (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (L : ArchSheet S x K err) (z : σ → ℂ) (b : S.Z.A) :
    (skinDisk S y L).pt z b = L.point z b := rfl

theorem skinDisk_on (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (L : ArchSheet S x K err) (u : Hom (skinHall S y) W)
    (hf : u.ψ ∘ g = S.Z.b) :
    (skinDisk S y L).On (u.ψ ∘ g ∘ idx) := by
  intro z hz
  funext j
  exact (congrArg (L.point z) (congrFun hf (idx j))).trans (L.lift z hz j)

theorem skinDisk_continuous (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (L : ArchSheet S x K err) :
    ContinuousOn (skinDisk S y L).pt (skinDisk S y L).ball := by
  rw [continuousOn_iff_continuous_domRestrict,Sol.continuous_iff]
  exact fun b => continuousOn_iff_continuous_domRestrict.mp (L.holo b).continuousOn

/-- The section agrees with the marked affine coordinates on the entire
disk, so the same uniform error is valid after passage to Hall.Pt. -/
theorem skinDisk_close (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (L : ArchSheet S x K err) (u : Hom (skinHall S y) W) (hf : u.ψ ∘ g = S.Z.b)
    (z : σ → ℂ) (hz : z ∈ (skinDisk S y L).ball) :
    ‖u.pt ((skinDisk S y L).pt z) ∘ g - x‖ ≤ err := by
  have he : u.pt ((skinDisk S y L).pt z) ∘ g = L.point z ∘ S.Z.b :=
    funext fun i => congrArg (L.point z) (congrFun hf i)
  rw [he]
  exact L.close z hz

end AbsoluteHodge.Bridge.SeedRetention
