module
public import Bridge.OrbitRealMember
public import Bridge.OrbitRealProduct

/-! On the center of a family in X × B, containment of a horizontal
cycle is a single equation on X. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory Limits SFT
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {T B : Scheme.{0}} {X : SchFT ℚ}
    (α : F.X.X ≅ X.X ⨯ B) (E : T ⟶ Sp ℚ) {Y Z : SFT T}
    (a : Y.X ⟶ F.X.X)

def collapse : (X.baseChange E).X ⨯ B ⟶ F.X.X :=
  prod.map (X.cart E).hom (𝟙 B) ≫ α.inv

def level : Y.X ⟶ B := a ≫ α.hom ≫ prod.snd

def first : Y ⟶ X.baseChange E :=
  ⟨(X.cart E).pb.lift (a ≫ α.hom ≫ prod.fst) Y.π (Subsingleton.elim ..),
    (X.cart E).pb.lift_snd ..⟩

theorem pairing :
    a = prod.lift (first α E (Y := Y) a).hom (level α a) ≫ collapse α E := by
  have e : (first α E (Y := Y) a).hom ≫ (X.cart E).hom = a ≫ α.hom ≫ prod.fst :=
    (X.cart E).pb.lift_fst ..
  apply (cancel_mono α.hom).mp
  rw [collapse,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply prod.hom_ext <;> simp [e,level]

def horizontal (z : Z ⟶ X.baseChange E) (s : T ⟶ B) : Z.X ⟶ F.X.X :=
  prod.lift (z.hom ≫ (X.cart E).hom) (Z.π ≫ s) ≫ α.inv

variable {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    {y : Y.X ⟶ A.S.X} (sq : IsPullback y Y.π A.f (E ≫ D.zero))

include sq in
theorem lift_level (z : Z ⟶ X.baseChange E) (s : T ⟶ B)
    (hg : (horizontal α E z s).rawMap A.g = 0) :
    ∃ i : Z ⟶ Y, i ≫ first α E (y ≫ A.p) = z ∧
      i.hom ≫ level α (y ≫ A.p) = Z.π ≫ s := by
  obtain ⟨i,hi⟩ := D.cycle sq _ hg
  have e : i.hom ≫ (y ≫ A.p) ≫ α.hom =
      prod.lift (z.hom ≫ (X.cart E).hom) (Z.π ≫ s) := by
    rw [← Category.assoc i.hom (y ≫ A.p),hi,horizontal,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  refine ⟨i,Hom.ext ((X.cart E).pb.hom_ext ?_ ((i ≫ first α E (y ≫ A.p)).over.trans z.over.symm)),?_⟩
  · have f : (first α E (Y := Y) (y ≫ A.p)).hom ≫ (X.cart E).hom =
        (y ≫ A.p) ≫ α.hom ≫ prod.fst := (X.cart E).pb.lift_fst ..
    rw [comp_hom,Category.assoc,f]
    simpa only [Category.assoc,prod.lift_fst] using e =≫ prod.fst
  · simpa only [level,Category.assoc,prod.lift_snd] using e =≫ prod.snd

end AbsoluteHodge.Bridge.Disk.Ambient
