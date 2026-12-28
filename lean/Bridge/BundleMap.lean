module
public import Bridge.BundleSlice
public import Bridge.BundleSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

open Cell PeriodBounds.GeometricFamilies
variable {H : Hall} (X : SchFT H.A) (m : ℕ)

structure TestSlice where
  I : Type
  [ft : Fintype I]
  D : Hall
  F : Pass D H
  pt : F.Pointed
  faithful : Function.Injective D.a
  Y : SchFT D.A
  back : SFT.Cart (Sp.map F.ψ) Y X
  A : SchFT D.A
  g : I → (A ⟶ Y)
  good : Compatible (single A)
  smooth : Smooth A.π
  affine : IsAffine A.X
  dim : ∀ y, A.π.rdim y = m
  inj : jointly (fun i => (g i).an (D.seat (D.loc D.zero))) (m:ℤ)
  conn : PathConnectedSpace (A.pt (D.seat (D.loc D.zero)))

attribute [instance] TestSlice.ft

theorem spread_test {I : Type} [Fintype I] {K : Type} [Field K] [CharZero K] [Algebra H.A K]
    (s : K →+* ℂ) (e : s.comp (algebraMap H.A K) = H.a.toRingHom)
    (fp : IsFP X.π) {A : SchFT K} [Smooth A.π] [IsAffine A.X]
    (r : I → (A ⟶ X.baseChange (Sp.map (algebraMap H.A K)))) (da : ∀ y, A.π.rdim y = m)
    (ok : jointly (fun i => (r i).an (Sp.pt s)) (m:ℤ))
    (ca : PathConnectedSpace (A.pt (Sp.pt s))) : Nonempty (TestSlice X m) := by
  let := Resolution.assembled
  obtain ⟨z,P,g,a,x,sq,aff,dm⟩ := (fixed_family X fp r m da).exists
  let T := stage H.A K z
  obtain ⟨D,F,ρ,pt,hi,comm,p⟩ := refine_stage H s e z
  let u := Sp.map ρ
  let v := Sp.map (algebraMap H.A T)
  have eq : u ≫ v = Sp.map F.ψ := (Sp.map_comp ..).symm.trans (congrArg Sp.map comm)
  let b := P.U.cart u
  have ab : IsAffineHom P.U.π := by infer_instance
  have ab' : IsAffineHom (P.U.baseChange u).π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) b.pb ab
  have sb : Smooth (P.U.baseChange u).π :=
    MorphismProperty.of_isPullback (P := @Smooth) b.pb (inferInstanceAs (Smooth P.U.π))
  refine ⟨⟨I,D,F,pt,hi,_,(((X.baseChange v).cart u).comp (X.cart v)).cast eq,
    _,fun i => (g i).baseChange u,(Compatible.single P).pull (Along.isCart_singleCart b),sb,
    isAffine_of_isAffineHom (P.U.baseChange u).π,?_,?_,?_⟩⟩
  · intro y
    exact (Scheme.Hom.rdim_baseChange b.pb y).trans (dm _)
  · exact (jointly_cart (fun i => SFT.comm_baseChange (g i) u) p).mpr
      ((jointly_cart sq (s := Sp.pt s) rfl).mp ok)
  · have h₁ := a.isHomeomorph_an (s := Sp.pt s) rfl
    have h₂ := b.isHomeomorph_an p
    have con := h₁.surjective.pathConnectedSpace h₁.continuous
    exact h₂.homeomorph.symm.surjective.pathConnectedSpace h₂.homeomorph.symm.continuous


theorem test_slice [Smooth X.π] [IsAffine X.X] (pos : 0 < m)
    (dim : ∀ x, X.π.rdim x = m) [Nonempty (X.pt (H.seat (H.loc H.zero)))] :
    Nonempty (TestSlice X m) := by
  let : Algebra H.A ℂ := H.a.toRingHom.toAlgebra
  let u := Sp.map (algebraMap H.A ℂ)
  let V := X.baseChange u
  have eq : u.pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc H.zero) := by
    rw [H.loc_zero]
    unfold u
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have : Nonempty (V.pt (Sp.pt (RingHom.id ℂ))) :=
    Nonempty.map ((X.cart u).ptHomeo eq).symm inferInstance
  have sm : Smooth V.π := MorphismProperty.of_isPullback (P := @Smooth) (X.cart u).pb inferInstance
  have : IsAffineHom V.π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (X.cart u).pb inferInstance
  have : IsAffine V.X := isAffine_of_isAffineHom V.π
  have dv (x : V.X) : V.π.rdim x = m :=
    (Scheme.Hom.rdim_baseChange (X.cart u).pb x).trans (dim _)
  obtain ⟨I,ft,Z,f,hz,az,dz,cz,inj⟩ := connected_slice V dv pos
  exact spread_test X m (RingHom.id ℂ) rfl (by constructor) f dz inj cz

#print axioms spread_test
#print axioms test_slice
end AbsoluteHodge.Bridge.Affine

