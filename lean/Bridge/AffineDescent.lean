module
public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec
public import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-! Simultaneous descent of a specified arrow with affine source.
Adapt the uniform-family construction of OpenAI/math Geo/Limit/SnPairSpec. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread
set_option maxHeartbeats 1400000
variable {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (S : Tower (WithTop I)) [S.Good]

def Model {A X : SFT (S.obj ⊤)} (f : A ⟶ X) (i : I) : Prop :=
  ∃ (B Y : SFT (S.obj ↑i)) (g : B ⟶ Y)
    (a : SFT.Cart (S.map le_top) A B) (x : SFT.Cart (S.map le_top) X Y),
    a.Comm x f g ∧ IsAffineHom B.π ∧
    (∃ P : SnPair (S.obj ↑i), P.U = B) ∧ (∃ Q : SnPair (S.obj ↑i), Q.U = Y)

theorem descend {A X : SFT (S.obj ⊤)} (f : A ⟶ X)
    (ha : ∃ P : SnPair (S.obj ⊤), P.U = A)
    (hx : ∃ Q : SnPair (S.obj ⊤), Q.U = X) (aff : IsAffineHom A.π) :
    ∀ᶠ i in atTop, Model S f i := by
  have fa : IsFP A.π := by obtain ⟨P,rfl⟩ := ha; constructor
  have fx : IsFP X.π := by obtain ⟨P,rfl⟩ := hx; constructor
  obtain ⟨c,⟨A',⟨u⟩⟩,⟨X',⟨v⟩⟩⟩ := ((spread_obj S A fa).and (spread_obj S X fx)).exists
  obtain ⟨d,hcd,g,hg⟩ := (u.spread_hom v f).exists
  have sa := SnPairSpread.eventual (u.res hcd) ha
  have sx := SnPairSpread.eventual (v.res hcd) hx
  have af := (u.res hcd).spread (@IsAffineHom) aff
  refine From.start d ((af.and (sa.and sx)).from_scope.mono ?_)
  intro i hdi ok
  let j := Scope.of i hdi
  exact ⟨_,_,g.val j,_,_,hg (show j ≤ ⊤ from le_top), (ok ⊥).1,(ok ⊥).2⟩

#print axioms descend
end AbsoluteHodge.Bridge.Affine
