module
public import Bridge.GateGeneral
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
set_option maxHeartbeats 240000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle
variable {R 𝕜 : Type} [CommRing R] [Infinite R] [Field 𝕜] (φ : R →+* 𝕜) (inj : Function.Injective φ)
open ProjectiveLine
variable [Algebra ℚ R] (M : AffineCompactification R) {a : ℕ}
local notation "M₁" => M.baseChange φ
local notation "π₀" => ProjectiveLine.π M.bar.X
local notation "P₀" => cylinderMap M φ


abbrev levels {R : Type} [CommRing R] (N : AffineCompactification R) {a : ℕ}
    (T : Fin a → N.bar.X.IdealSheafData) : Option (Fin a) → (ambient N).X.IdealSheafData :=
  fun i => Option.elim i (doubleIdeal N.bar.X) (fun j => (T j).comap (ProjectiveLine.π N.bar.X))

omit [Algebra ℚ R] [Infinite R] in
theorem pull_levels {B : Type} [CommRing B] (φ : R →+* B) (M : AffineCompactification R) (T : Fin a → M.bar.X.IdealSheafData) (i : Option (Fin a)) :
    (levels M T i).comap (cylinderMap M φ) = levels (M.baseChange φ) (fun j => (T j).comap ((M.bar.cart (Sp.map φ)).hom)) i := by
  cases i with
  | none => exact double_comap _
  | some j =>
    change ((T j).comap (ProjectiveLine.π M.bar.X)).comap (ProjectiveLine.map ((M.bar.cart (Sp.map φ)).hom)) =
      ((T j).comap ((M.bar.cart (Sp.map φ)).hom)).comap (ProjectiveLine.π _)
    rw [← comap_comp,map_π,comap_comp]

omit [Infinite R] in
theorem upstairs_field {T : Fin a → M.bar.X.IdealSheafData}
    (h : (M₁).bar.π.SNC (Sum.elim (fun i => (M.D i).comap ((M.bar.cart (Sp.map φ)).hom)) (fun i => (T i).comap ((M.bar.cart (Sp.map φ)).hom)))) :
    (ambient (M₁)).π.SNC (Sum.elim (fun i => (boundary M i).comap (P₀))
      (fun i => (levels M T i).comap (P₀))) := by
  simp only [pull_levels φ M T,boundary_comap M φ]
  let N := M.baseChange φ
  let e := Equiv.sumAssoc N.Label (Fin 2) Unit
  have idn (i) : withMarkers N i =
      Sum.elim (fun i => (N.D i).comap (ProjectiveLine.π N.bar.X))
        (Sum.elim (centerIdeal N.bar.X) (fun _ : Unit => doubleIdeal N.bar.X)) (e i) := by
    rcases i with (i|i)|i <;> rfl
  have sn := line_snc N.bar.X (N.bar.π ≫ Sp.map (φ.comp (algebraMap ℚ R)))
  exact upstairs (G := ambient N) (R := boundary N) (U := doubleIdeal N.bar.X)
    (X := N.bar) (D := N.D) (p := ProjectiveLine.π N.bar.X) rfl sn e.injective idn h

include inj in
theorem horizontal_over (a : ℕ) :
    ∃ T : Fin a → M.bar.X.IdealSheafData,
      (∀ i, IsAffineOpen (T i).support.compl) ∧
      (∀ i, ∃ (L : (ambient M).X.Line) (t : (ambient M).X.Raw), L.Reg t ∧
        ∀ x, (levels M T i).stalk x = Ideal.span {t x}) ∧
      (ambient (M₁)).π.SNC (Sum.elim (fun i => (boundary M i).comap (P₀))
        (fun i => (levels M T i).comap (P₀))) := by
  have := M.projective
  have := IsProjective.isProper M.bar.π
  have := (M₁).projective
  have := IsProjective.isProper (M₁).bar.π
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple M.bar.π
  obtain ⟨t,T,rt,et,h⟩ := transverse_rows φ inj (M.bar.cart (Sp.map φ)).pb
    (D := M.D) (M₁).snc (fun _ : Fin a => L) (fun _ => hL)
  refine ⟨T,fun i => aff_section hL (rt i) (et i),?_,upstairs_field φ M h⟩
  intro i
  cases i with
  | none => exact ((marker_snc M (Sp.map (algebraMap ℚ R))).isCartier (Sum.inr ())).exists_line
  | some j => exact ⟨_,_,(rt j).pull (π₀),stalk_section (π₀) (et j)⟩

#print axioms pull_levels
#print axioms upstairs_field
#print axioms horizontal_over
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
