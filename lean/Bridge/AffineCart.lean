module
public import Bridge.AffineDescent
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-! Keep the same generic arrow and its two cartesian identifications
on one finite type base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Betti Spread
set_option maxHeartbeats 1200000
variable {S T : Scheme.{0}} {u : S ⟶ T} {A X : SFT S} {B Y : SFT T}
    {a : SFT.Cart u A B} {x : SFT.Cart u X Y} {f : A ⟶ X} {g : B ⟶ Y}
    {s : S.pt ℂ} {t : T.pt ℂ} {i : ℤ}

theorem cart_inj (sq : a.Comm x f g) (e : u.pt s = t) :
    Function.Injective (pullH ℚ (f.an s) i) ↔ Function.Injective (pullH ℚ (g.an t) i) := by
  have eq := sq.an e
  have hx := pullH_bijective ℚ _ (x.isHomeomorph_an e) i
  have ha := pullH_bijective ℚ _ (a.isHomeomorph_an e) i
  constructor
  · intro inj v w h
    apply hx.injective
    apply inj
    rw [← pullH_comp_apply,← pullH_comp_apply,eq,pullH_comp_apply,pullH_comp_apply,h]
  · intro inj v w h
    obtain ⟨v,rfl⟩ := hx.surjective v
    obtain ⟨w,rfl⟩ := hx.surjective w
    rw [← pullH_comp_apply,← pullH_comp_apply,eq,pullH_comp_apply,pullH_comp_apply] at h
    rw [inj (ha.injective h)]

variable {K : Type} [Field K] [CharZero K]
abbrev coeff (z : Finset K) := Algebra.adjoin ℤ (z : Set K)

theorem field_model [Resolution] {U V : SchFT K} [Smooth U.π] [IsAffine U.X]
    [Smooth V.π] [IsQuasiProjective V.π] (r : U ⟶ V) :
    ∀ᶠ z : Finset K in atTop,
      ∃ (P Q : SNC (coeff z)) (g : P.U ⟶ Q.U)
        (a : SFT.Cart (Sp.map (coeff z).val.toRingHom) U P.U)
        (x : SFT.Cart (Sp.map (coeff z).val.toRingHom) V Q.U),
        a.Comm x r g ∧ IsAffine P.U.X := by
  obtain ⟨M,hM,_⟩ := SnPair.compactify_affine U
  obtain ⟨N,hN,_⟩ := SnPair.compactify V
  have af : IsAffineHom U.π := by infer_instance
  filter_upwards [descend (RingTower.fg ℤ K).spec r ⟨M,hM⟩ ⟨N,hN⟩ af] with z h
  obtain ⟨B,Y,g,a,x,sq,aff,⟨P,rfl⟩,⟨Q,rfl⟩⟩ := h
  exact ⟨P,Q,g,a,x,sq,isAffine_of_isAffineHom P.U.π⟩

#print axioms cart_inj
#print axioms field_model
end AbsoluteHodge.Bridge.Affine
