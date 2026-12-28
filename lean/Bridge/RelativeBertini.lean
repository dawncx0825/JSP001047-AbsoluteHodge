module
public import Bridge.RelativeCoefficients

/-! Relative Bertini over an infinite domain. The same section works
after every base change whose image lies in one nonempty base open. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open scoped nonZeroDivisors
variable {R : Type} [CommRing R] {κ : Type}

theorem snc_over_open {S : Scheme.{0}} {Y X : Scheme.{0}}
    {p : Y ⟶ S} {f : X ⟶ Sp R} {u : Y ⟶ X} {v : S ⟶ Sp R}
    {D : κ → X.IdealSheafData} [Finite κ] (sq : IsPullback u p f v)
    (U : (Sp R).Opens) (good : ∀ x, f x ∈ U → f.SNCAt x D)
    (inside : ∀ s, v s ∈ U) : p.SNC (fun i => (D i).comap u) := by
  apply snc_iff.mpr
  intro y
  apply SNCAt.baseChange sq
  exact good _ (by rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]; exact inside _)

theorem bertini_open [IsDomain R] [Infinite R] (X : SchFT R) [IsProper X.π]
    {D : κ → X.X.IdealSheafData} (hd : X.π.SNC D)
    {L : X.X.Line} (ha : L.IsVeryAmple X.π) :
    ∃ (g : X.X.Raw) (I : X.X.IdealSheafData) (U : (Sp R).Opens),
      L.Reg g ∧ (∀ x, I.stalk x = Ideal.span {g x}) ∧ (U : Set (Sp R)).Nonempty ∧
      ∀ x, X.π x ∈ U → X.π.SNCAt x (fun k => Option.elim k I D) := by
  let K := FractionRing R
  let φ := algebraMap R K
  let y := X.cart (Sp.map φ)
  have := hd.smooth
  have := hd.finite
  obtain ⟨g,I,rg,hI,good⟩ := transverse_on_fiber y.pb (IsFractionRing.injective R K) hd ha
  have fg : ∀ k, (Option.elim k I D).FG := by
    rintro (_|k)
    · exact fg_line rg hI
    · exact hd.fg k
  let t : Sp K := (Sp.pt (RingHom.id K)).support
  obtain ⟨U,mem,snc⟩ := good.exists_snc_restrict y.pb (D := fun k => Option.elim k I D)
    fg (bijective_mapOs_localization R⁰ t)
  exact ⟨g,I,U,rg,hI,⟨_,mem⟩,(snc_restrict_iff U).mp snc⟩

#print axioms snc_over_open
#print axioms bertini_open
end AbsoluteHodge.Bridge.Affine.Pencil
