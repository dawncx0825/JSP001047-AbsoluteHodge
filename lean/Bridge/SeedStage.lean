module
public import Bridge.SeedFrame
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension

/-! Compactify a fixed family over a finite coefficient stage. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000

variable {R K : Type} [CommRing R] [Field K] [CharZero K] [Resolution]
    {m : ℕ}

theorem frame_field (V : SchFT K) [Smooth V.π] [IsAffine V.X]
    (dim : ∀ x, V.π.rdim x = m) : Framed V m := by
  obtain ⟨M,hp,h⟩ := Resolution.compactifyAffine V.π inferInstance
  exact ⟨M.snPair (U := V) rfl,rfl,h,M.rdim_eq dim⟩

omit [CharZero K] [Resolution] in
theorem Framed.realize {V : SchFT R} (h : Framed V m) :
    ∃ M : AffineCompactification R, M.U = V ∧ M.d = m := by
  obtain ⟨P,e,hp,dim⟩ := h
  have := P.snc.finite
  exact ⟨{ toSnPair := P, ft := Fintype.ofFinite P.Label, d := m, rdim_eq := dim, hyperplane := hp },e,rfl⟩

theorem frame_stages (K : Type) [Field K] [CharZero K] [Algebra R K]
    (Z : SchFT R) [Smooth Z.π] [IsAffine Z.X] (fp : IsFP Z.π)
    (dim : ∀ x, Z.π.rdim x = m) :
    ∀ᶠ z : Finset K in atTop, Framed (Z.baseChange (Sp.map (algebraMap R (stage R K z)))) m := by
  let S := (RingTower.fg R K).spec
  let c : Finset K := ∅
  have hb : FixedBase S (fun i : Scope c => base R K i.idx) :=
    fun _ _ _ => natural ..
  let v := hb.baseChange Z fp
  let u := Sp.map (algebraMap R K)
  let V := Z.baseChange u
  have sm : Smooth V.π :=
    MorphismProperty.of_isPullback (P := @Smooth) (Z.cart u).pb inferInstance
  have af : IsAffineHom V.π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (Z.cart u).pb inferInstance
  have : IsAffine V.X := isAffine_of_isAffineHom V.π
  have dv (x : V.X) : V.π.rdim x = m :=
    (Scheme.Hom.rdim_baseChange (Z.cart u).pb x).trans (dim _)
  have ok := Framed.eventual v (frame_field V dv)
  exact From.start c (ok.from_scope.mono fun i _ h => h ⊥)

#print axioms frame_field
#print axioms Framed.realize
#print axioms frame_stages
end AbsoluteHodge.Bridge.Affine
