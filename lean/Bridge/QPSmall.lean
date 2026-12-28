module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image

/-! A small family of representatives for smooth quasi-projective schemes
over a field. Smoothness ensures reducedness, so the image of an immersion
into a fixed projective space determines the source up to isomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate

namespace QPSmall
variable {R S T I J : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Relabel the homogeneous coordinates of a projective point, over any ring. -/
def relabel (e : J ≃ I) (x : PS.Point I S) : PS.Point J S :=
  PS.Point.of x.line (x.coord ∘ e) (by rw [e.surjective.range_comp, x.span])

theorem relabel_rep (e : J ≃ I) (x : PS.Point I S) :
    (relabel e x).Rep x.line (x.coord ∘ e) :=
  PS.Point.rep_of _ _ _

theorem relabel_inv (e : J ≃ I) (x : PS.Point I S) :
    relabel e.symm (relabel e x) = x := by
  apply PS.Point.eq_of_equiv _ _
    ((relabel_rep e.symm (relabel e x)).equiv.trans (relabel_rep e x).equiv)
  intro i
  rw [LinearEquiv.trans_apply, PS.Point.Rep.equiv_coord, Function.comp_apply,
    PS.Point.Rep.equiv_coord, Function.comp_apply, Equiv.apply_symm_apply]

theorem relabel_map (e : J ≃ I) (x : PS.Point I S) (f : S →+* T) :
    relabel e (x.map f) = (relabel e x).map f := by
  apply Eq.symm
  apply PS.Point.map_eq_iff.mpr
  exact PS.Point.maps_of_rep (relabel_rep e x) (relabel_rep e (x.map f))
    (x.maps_map f).choose (fun j => (x.maps_map f).choose_spec (e j))

def projectiveIso (R : Type) [CommRing R] (e : J ≃ I) : PS R I ≅ PS R J :=
  Sch.isoOfBijective
    { app := fun _ => relabel e
      naturality := fun i _ x => relabel_map e x i }
    (fun {S} _ _ => (show PS.Point I S ≃ PS.Point J S from
      ⟨relabel e, relabel e.symm, relabel_inv e, relabel_inv e.symm⟩).bijective)

/-- A map from a reduced scheme factors through an immersion whenever the
underlying image is contained in that immersion's image. -/
theorem lift {A B C : Scheme.{0}} (i : B ⟶ C) [hi : IsImmersion i]
    (f : A ⟶ C) [AlgebraicGeometry.IsReduced A]
    (h : Set.range f ⊆ Set.range i) : ∃ g, g ≫ i = f := by
  obtain ⟨W,j,k,hj,hk,rfl⟩ := IsImmersion.isImmersion_iff_exists.mp hi
  have hs : Set.range f ⊆ Set.range k :=
    h.trans (Set.range_comp_subset_range j k)
  let v := IsOpenImmersion.lift k f hs
  have hv : v ≫ k = f := IsOpenImmersion.lift_fac _ _ _
  have ht : Set.range v ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := h (Set.mem_range_self a)
    refine ⟨b,k.isOpenEmbedding.injective ?_⟩
    change (j ≫ k) b = (v ≫ k) a
    rw [hv]
    exact hb
  obtain ⟨g,hg⟩ := Sch.lift_closed_scheme j v ht
  exact ⟨g, by rw [← Category.assoc,hg,hv]⟩

variable {k : Type} [Field k] {X Y : QP k} {P : Sch k}

theorem factor (i : Y.space ⟶ P) [IsImmersion i.scheme.left]
    (f : X.space ⟶ P) (h : Set.range f.scheme.left ⊆ Set.range i.scheme.left) :
    ∃ g : X.space ⟶ Y.space, g ≫ i = f := by
  have := SmoothIntegral.reduced X.space.scheme.hom
  obtain ⟨g,hg⟩ := lift _ _ h
  let u : X.space.scheme ⟶ Y.space.scheme := Over.homMk g
    (by rw [← Over.w i.scheme, ← Category.assoc, hg, Over.w])
  refine ⟨(Sch.toOver k).preimage u, (Sch.toOver k).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage]
  ext1
  exact hg

theorem iso_of_image (f : X.space ⟶ P) (g : Y.space ⟶ P)
    [IsImmersion f.scheme.left] [IsImmersion g.scheme.left]
    (h : Set.range f.scheme.left = Set.range g.scheme.left) : Nonempty (X ≅ Y) := by
  obtain ⟨u,hu⟩ := factor g f h.le
  obtain ⟨v,hv⟩ := factor f g h.ge
  have : Mono f := (Sch.mono_scheme_iff _).mp inferInstance
  have : Mono g := (Sch.mono_scheme_iff _).mp inferInstance
  exact ⟨QP.isoMk ⟨u,v,
    (cancel_mono f).mp (by rw [Category.assoc,hv,hu,Category.id_comp]),
    (cancel_mono g).mp (by rw [Category.assoc,hu,hv,Category.id_comp])⟩⟩

abbrev Index (k : Type) [Field k] := Σ n : ℕ, Set (PS k (Fin n)).scheme.left

def Realizes (z : Index k) (X : QP k) : Prop :=
  ∃ f : X.space ⟶ PS k (Fin z.1), IsImmersion f.scheme.left ∧ Set.range f.scheme.left = z.2

theorem has_index (X : QP k) : ∃ z, Realizes z X := by
  obtain ⟨I,hI,f,hf⟩ := X.qp
  let e := projectiveIso k (Finite.equivFin I).symm
  have he := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
  refine ⟨⟨Nat.card I, Set.range (f ≫ e.hom).scheme.left⟩, f ≫ e.hom, ?_, rfl⟩
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

theorem unique {z : Index k} (hx : Realizes z X) (hy : Realizes z Y) : Nonempty (X ≅ Y) := by
  obtain ⟨f,hf,ef⟩ := hx
  obtain ⟨g,hg,eg⟩ := hy
  exact iso_of_image f g (ef.trans eg.symm)

end QPSmall

theorem qp_small (k : Type) [Field k] :
    ∃ (ι : Type) (Z : ι → QP k), ∀ X : QP k, ∃ i, Nonempty (X ≅ Z i) := by
  refine ⟨{z : QPSmall.Index k // ∃ X, QPSmall.Realizes z X}, fun i => i.property.choose, ?_⟩
  intro X
  obtain ⟨z,hz⟩ := QPSmall.has_index X
  let i : {z : QPSmall.Index k // ∃ X, QPSmall.Realizes z X} := ⟨z,X,hz⟩
  exact ⟨i, QPSmall.unique hz i.property.choose_spec⟩

end AbsoluteHodge.Bridge
