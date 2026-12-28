module
public import Bridge.AffineCrossPath
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchCompat
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeCross
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs

/-! Use a common complex fiber and the product cartesian arrow.
The matrix is the rational Betti matrix of the original markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1500000

private theorem complete_frame [Cell.Frames.Existence] {Z : Cell (SchFT ℂ)}
    {s : ℂ →+* ℂ} {i : ℤ} {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I ℚ (Z.HB (Sp.pt s) ℚ i)) : ∃ r : Z.Frames s i I, r.b = b := by
  obtain ⟨m,⟨r⟩⟩ := Z.exists_frames s i
  let e : Fin m ≃ I := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis r.b,finrank_eq_card_basis b])
  exact ⟨⟨b,r.d.reindex e⟩,rfl⟩

variable {H : Hall} {X Y : Cell (SchFT H.A)} {i j d : ℤ} (h : i+j=d)
    {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] (a : Marking H I X i) (b : Marking H J Y j)
    (c : Marking H L (X ⊗ Y) d) {p : ℕ} [Fact p.Prime]
    {A : ArithmeticSystem p H I} {B : ArithmeticSystem p H J} {C : ArithmeticSystem p H L}

    {R : HodgeSystem p H I} {U : HodgeSystem p H J} {V : HodgeSystem p H L}

theorem cross_mhs
    (ha : a.DefinesRail R) (hb : b.DefinesRail U) (hc : c.DefinesRail V) (t : H.Mark) :
    ((R.fiber t).tens (U.fiber t)).IsHom (V.fiber t)
      ((crossMatrix h a b c t).map (algebraMap ℚ ℂ)) := by
  let := FrameMixed.assembled
  let := Cell.HBFinite.assembled
  let := Cell.Frames.Existence.assemblyStep
  let f := (H.loc t).toRingHom
  have e : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc t) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have u := X.isCart_bc (Sp.map f)
  have v := Y.isCart_bc (Sp.map f)
  have w := u.prod v
  obtain ⟨l,hl⟩ := complete_frame ((a.b t).map (u.pullBEquiv ℚ i e))
  obtain ⟨m,hm⟩ := complete_frame ((b.b t).map (v.pullBEquiv ℚ j e))
  obtain ⟨n,hn⟩ := complete_frame ((c.b t).map (w.pullBEquiv ℚ d e))
  rw [FitsMHS.frames (ha.mhs t) u e l (fun j => by rw [hl,Basis.map_apply]; rfl),
    FitsMHS.frames (hb.mhs t) v e m (fun j => by rw [hm,Basis.map_apply]; rfl),
    FitsMHS.frames (hc.mhs t) w e n (fun j => by rw [hn,Basis.map_apply]; rfl)]
  have eq : crossMatrix h a b c t = LinearMap.toMatrix (l.b.tensorProduct m.b) n.b
      (TensorProduct.lift (crossB _ ℚ h)) := by
    have E := (Expresses.toMatrix_lift (a.b t) (b.b t) (c.b t) (crossB _ ℚ h)).map
      (((X.bc (Sp.map f)).prod (Y.bc (Sp.map f))).pullB ℚ d e)
    refine Expresses.unique ?_ (Expresses.toMatrix_lift ..) n.b.linearIndependent
    apply E.congr
    · intro r
      rw [hl,hm,Basis.map_apply,Basis.map_apply]
      exact Along.pullB_crossB ℚ h e _ _ _ _
    · intro j
      rw [hn,Basis.map_apply]; rfl
  rw [eq]
  exact Cell.Frames.mhs_cross h (fun hx hy => crossB_mem_F h hx hy) l m n

#print axioms cross_mhs
end AbsoluteHodge.Bridge.Affine
