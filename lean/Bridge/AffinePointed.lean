module
public import Bridge.AffineRefine
public import Bridge.AffinePure
public import Bridge.AffineMarked
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-! A relative affine slice over a pointed refinement of the original
marked base. Keep the cartesian arrow back to the original target. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies
set_option maxHeartbeats 2000000

variable {H : Hall} (X : SchFT H.A) (m : ℕ)

structure Slice where
  D : Hall
  F : Pass D H
  pt : F.Pointed
  faithful : Function.Injective D.a
  Y : SchFT D.A
  back : SFT.Cart (Sp.map F.ψ) Y X
  A : SchFT D.A
  g : A ⟶ Y
  good : Compatible (single A)
  smooth : Smooth A.π
  affine : IsAffine A.X
  dim : ∀ y, A.π.rdim y = m
  inj : ∀ i : ℤ, i ≤ m → Function.Injective (pullH ℚ (g.an (D.seat (D.loc D.zero))) i)

def Slice.Connected {X : SchFT H.A} {m : ℕ} (S : Slice X m) :=
  PathConnectedSpace (S.A.pt (S.D.seat (S.D.loc S.D.zero)))

theorem spread_slice {K : Type} [Field K] [CharZero K] [Algebra H.A K]
    (s : K →+* ℂ) (e : s.comp (algebraMap H.A K) = H.a.toRingHom)
    (fp : IsFP X.π) {A : SchFT K} [Smooth A.π] [IsAffine A.X]
    (r : A ⟶ X.baseChange (Sp.map (algebraMap H.A K))) (da : ∀ y, A.π.rdim y = m)
    (ok : ∀ i : ℤ, i ≤ m → Function.Injective (pullH ℚ (r.an (Sp.pt s)) i)) :
    ∃ S : Slice X m, PathConnectedSpace (A.pt (Sp.pt s)) → S.Connected := by
  let := Resolution.assembled
  obtain ⟨z,P,g,a,x,sq,aff,dm⟩ := (fixed_target X fp r m da).exists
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
  refine ⟨⟨D,F,pt,hi,_,(((X.baseChange v).cart u).comp (X.cart v)).cast eq,
    _,g.baseChange u,(Compatible.single P).pull (Along.isCart_singleCart b),sb,
    isAffine_of_isAffineHom (P.U.baseChange u).π,?_,?_⟩,?_⟩
  · intro y
    exact (Scheme.Hom.rdim_baseChange b.pb y).trans (dm _)
  · intro i le
    exact (cart_inj (SFT.comm_baseChange g u) p).mpr
      ((cart_inj sq (s := Sp.pt s) rfl).mp (ok i le))
  · intro ca
    have h₁ := a.isHomeomorph_an (s := Sp.pt s) rfl
    have h₂ := b.isHomeomorph_an p
    have con := h₁.surjective.pathConnectedSpace h₁.continuous
    exact h₂.homeomorph.symm.surjective.pathConnectedSpace h₂.homeomorph.symm.continuous

theorem slice_over {K : Type} [Field K] [CharZero K] [Algebra H.A K]
    (s : K →+* ℂ) (e : s.comp (algebraMap H.A K) = H.a.toRingHom)
    (fp : IsFP X.π) (pos : 0 < m)
    (h :
      let V := X.baseChange (Sp.map (algebraMap H.A K))
      Smooth V.π ∧ IsQuasiProjective V.π ∧ PathConnectedSpace (V.pt (Sp.pt s)) ∧
      ∀ x, m ≤ V.π.rdim x) : ∃ S : Slice X m, S.Connected := by
  let V := X.baseChange (Sp.map (algebraMap H.A K))
  obtain ⟨sm,qp,pc,dim⟩ := h
  obtain ⟨A,r,sa,af,da,ca,ok⟩ := uniform_slice s V pos dim
  obtain ⟨S,hS⟩ := spread_slice X m s e fp r da (ok s).2
  exact ⟨S,hS ca⟩

theorem pure_over [Smooth X.π] [IsQuasiProjective X.π] (fp : IsFP X.π) {d : ℕ}
    (dim : ∀ x, X.π.rdim x = d) : Nonempty (Slice X m) := by
  let : Algebra H.A ℂ := H.a.toRingHom.toAlgebra
  let u := Sp.map (algebraMap H.A ℂ)
  let V := X.baseChange u
  have sm : Smooth V.π :=
    MorphismProperty.of_isPullback (P := @Smooth) (X.cart u).pb inferInstance
  have qp : IsQuasiProjective V.π :=
    MorphismProperty.of_isPullback (P := @IsQuasiProjective) (X.cart u).pb inferInstance
  have dv (x : V.X) : V.π.rdim x = d :=
    (Scheme.Hom.rdim_baseChange (X.cart u).pb x).trans (dim _)
  obtain ⟨A,r,sa,af,da,ok⟩ := pure_slice V dv m
  obtain ⟨S,_⟩ := spread_slice X m (RingHom.id ℂ) rfl fp r da (ok (RingHom.id ℂ))
  exact ⟨S⟩

#print axioms spread_slice
#print axioms pure_over
#print axioms slice_over
end AbsoluteHodge.Bridge.Affine
