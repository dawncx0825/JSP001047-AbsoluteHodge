module
public import Bridge.BundleSource
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I] {S T : Scheme.{0}} {v : S ⟶ T}
  {A X : SFT S} {B Y : SFT T}
  {a : SFT.Cart v A B} {b : SFT.Cart v X Y} {p : I → (A ⟶ X)} {q : I → (B ⟶ Y)}
  {s : S.pt ℂ} {t : T.pt ℂ} {i : ℤ}

theorem jointly_cart (sq : ∀ j, a.Comm b (p j) (q j)) (e : v.pt s = t) :
    jointly (fun j => (p j).an s) i ↔ jointly (fun j => (q j).an t) i := by
  have hx := pullH_bijective ℚ _ (b.isHomeomorph_an e) i
  have ha := pullH_bijective ℚ _ (a.isHomeomorph_an e) i
  have h (x : cohom ℚ (Y.pt t) i) :
      (∑ j, pullH ℚ ((p j).an s) i) (pullH ℚ (b.an e) i x) =
        pullH ℚ (a.an e) i ((∑ j, pullH ℚ ((q j).an t) i) x) := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← pullH_comp_apply,← pullH_comp_apply,(sq j).an e]
  constructor
  · intro inj x y he
    apply hx.injective
    apply inj
    rw [h,h,he]
  · intro inj x y he
    obtain ⟨x,rfl⟩ := hx.surjective x
    obtain ⟨y,rfl⟩ := hx.surjective y
    rw [h,h] at he
    rw [inj (ha.injective he)]

theorem connected_slice (V : SchFT ℂ) [Smooth V.π] [IsAffine V.X]
    [Nonempty (V.pt (Sp.pt (RingHom.id ℂ)))] {m : ℕ}
    (dim : ∀ x, V.π.rdim x = m) (pos : 0 < m) :
    ∃ (J : Type) (_ : Fintype J) (Z : SchFT ℂ) (f : J → (Z ⟶ V)),
      Smooth Z.π ∧ IsAffine Z.X ∧ (∀ x, Z.π.rdim x = m) ∧
      PathConnectedSpace (Z.pt (Sp.pt (RingHom.id ℂ))) ∧
      jointly (fun j => (f j).an (Sp.pt (RingHom.id ℂ))) (m:ℤ) := by
  obtain ⟨J,ft,U,g,sm,af,d,co,inj⟩ := connected_source V (Sp.pt (RingHom.id ℂ)) dim pos
  have : IsQuasiProjective U.π := .of_affine _
  obtain ⟨Z,r,hz,az,dz,cz,hr⟩ := uniform_slice (RingHom.id ℂ) U pos d
  refine ⟨J,ft,Z,fun j => r ≫ g j,hz,az,dz,cz,?_⟩
  simp only [comp_an]
  exact jointly_comp _ _ ((hr _).2 _ le_rfl) inj

#print axioms jointly_cart
#print axioms connected_slice
end AbsoluteHodge.Bridge.Affine

