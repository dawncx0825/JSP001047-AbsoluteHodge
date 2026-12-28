module
public import Bridge.GateHorizontal
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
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


abbrev pattern {R : Type} [CommRing R] (M : AffineCompactification R) {a : ℕ}
    (T : Fin a → M.bar.X.IdealSheafData) (W : Option (Fin a) → (ambient M).X.IdealSheafData) :=
  Sum.elim (Sum.elim (boundary M) (levels M T)) W

def contains {R : Type} [CommRing R] (M : AffineCompactification R) {a : ℕ}
    (T : Fin a → M.bar.X.IdealSheafData) (W : Option (Fin a) → (ambient M).X.IdealSheafData)
    (g : (ambient M).X.Raw) : Prop :=
  ∀ {Z : Scheme.{0}} (z : Z ⟶ (ambient M).X),
    (∀ i, levels M T i ≤ z.ker ∨ W i ≤ z.ker) → z.rawMap g = 0

include inj in
theorem pattern_over (dim : M.d = 2*a)
    {L : (ambient M).X.Line} (ha : L.IsVeryAmple (ambient M).π) :
    ∀ᶠ n : ℕ in atTop, ∃ (g : (ambient M).X.Raw) (I : (ambient M).X.IdealSheafData)
      (T : Fin a → M.bar.X.IdealSheafData) (W : Option (Fin a) → (ambient M).X.IdealSheafData),
      (L^n).Reg g ∧ (∀ x, I.stalk x = Ideal.span {g x}) ∧
      (ambient (M₁)).π.SNC (fun i => (Option.elim i I (boundary M)).comap (P₀)) ∧
      (ambient (M₁)).π.SNC (fun i => (pattern M T W i).comap (P₀)) ∧
      (∀ i, (pattern M T W i).FG) ∧
      (∀ i, IsAffineOpen (T i).support.compl) ∧
      (∀ i, IsAffineOpen (W i).support.compl) ∧ contains M T W g := by
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have := projective (M₁)
  have := IsProjective.isProper (ambient (M₁)).π
  obtain ⟨T,af,lin,h⟩ := horizontal_over φ inj M a
  choose A t rt et using lin
  have lt (z) : (ambient (M₁)).π.rdim z < 2 * Fintype.card (Option (Fin a)) := by
    rw [dimension,Fintype.card_option,Fintype.card_fin]
    change M.d + 1 < _
    omega
  filter_upwards [general_member φ inj (cylinder_square M φ) h et rt lt ha] with n hn
  obtain ⟨g,I,W,reg,st,good,sn,fg,aw,v⟩ := hn
  refine ⟨g,I,T,W,reg,st,?_,?_,?_,af,aw,v⟩
  · convert good using 1
    funext i
    cases i <;> rfl
  · convert sn using 1
    funext i
    rcases i with (i|i)|i <;> rfl
  · rintro ((i|i)|i)
    · exact (snc M).fg i
    · exact fg_line (rt i) (et i)
    · exact fg i

#print axioms pattern_over
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
