module
public import Bridge.CuspDualTwist
public import Bridge.ReadingCart
public import Bridge.ReadingLift
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames
public import Bridge.TateMultiplicative
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import ComparisonBridge.Full

/-! In the marked dual basis the filtered inverse of Poincaré duality
has identity matrix. Both filtrations use the given markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell Betti MumfordTate Groups MumfordTate.Spec
open PeriodBounds GeometricFamilies AbsoluteHodge.Bridge.Affine.Reading
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
variable {I : Type} [DecidableEq I] [Fintype I]
    {K : Type} [Field K] {s : K →+* ℂ} {D X U : SchFT K}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}
attribute [local instance] AnRegular.assembled Poincare.assembled KunB.assemblyStep
    ArtinKit.assembled ArchTateTheory.assembled FrameMixed.assembled

theorem identity_pd (P : SFT.PDPair b j d) (ev : Even (d:ℤ))
    (u : (single U).Frames s d I) (v : (Cell.pair b).Frames s d I)
    (read : ∀ r t, dualPairB (Sp.pt s) ℚ b j d (show (d:ℤ)+d=2*d by omega)
      (u.b r) (v.b t) = (1 : Matrix I I ℚ) r t) :
    pdMatrix u v j d (by omega) = 1 := by
  have h (t : I) : contraction s b j d (i := d) (k := d) (by omega) (u.b.dualBasis t) =
      v.b t := by
    apply (isInverse_dualPairB (Sp.pt s) ℚ P
      (show (d:ℤ)+d=2*d by omega)).bijective_right.injective
    apply u.b.ext
    intro r
    change dualPairB (Sp.pt s) ℚ b j d (show (d:ℤ)+d=2*d by omega) (u.b r)
      (contraction s b j d (show (d:ℤ)+d=2*d by omega) (u.b.dualBasis t)) =
      dualPairB (Sp.pt s) ℚ b j d (show (d:ℤ)+d=2*d by omega) (u.b r) (v.b t)
    rw [contraction_evaluation P _ ev,read]
    simp [Basis.dualBasis_apply, Matrix.one_apply, Finsupp.single_apply,eq_comm]
  ext r t
  rw [pdMatrix,LinearMap.toMatrixOver_apply,h]
  simp [Matrix.one_apply, Finsupp.single_apply,eq_comm]

section
variable {R : Type} [CommRing R] {q : R →+* ℂ}
    {D X U : SchFT R} {b : D ⟶ X} {j : U ⟶ X} {a : ℤ}
    {u : Basis I ℚ ((single U).HB (Sp.pt q) ℚ d)}
    {v : Basis I ℚ ((Cell.pair b).HB (Sp.pt q) ℚ d)}
    {M : MHS I}

abbrev relativeLeg (b : D ⟶ X) (q : R →+* ℂ) :=
  Along.pairCart _ _ _ _ (SFT.comm_baseChange b (Sp.map q))

theorem dual_read (P : SFT.PDPair b j d) (e : 2*a=(d:ℤ))
    (hm : FitsMHS (Sp.pt q) u M)
    (read : ∀ r t, dualPairB (Sp.pt q) ℚ b j d (show (d:ℤ)+d=2*d by omega)
      (u r) (v t) = (1 : Matrix I I ℚ) r t)
    {x : I × Unit → ℂ} {r : ℤ} :
    let y := (relativeLeg b q).pullB ℂ d (afterPt q) (betti v (atUnit x))
    (x ∈ (M.tens (MHS.step Unit (-a))).dual.F r →
      y ∈ (Cell.pair (b.baseChange (Sp.map q))).F (RingHom.id ℂ) d (r+a)) ∧
    (x ∈ (M.tens (MHS.step Unit (-a))).dual.W r →
      y ∈ (Cell.pair (b.baseChange (Sp.map q))).W (RingHom.id ℂ) ℂ d (r+d)) := by
  let := Cell.Frames.Existence.assemblyStep
  let g := Sp.map q
  let h := afterPt q
  let hu := Along.isCart_singleCart (U.cart g)
  let hv := Along.isCart_pairCart (SFT.comm_baseChange b g)
  let f := Frames.ofB (s := RingHom.id ℂ) (u.map (hu.pullBEquiv ℚ d h))
  let l := Frames.ofB (s := RingHom.id ℂ) (v.map (hv.pullBEquiv ℚ d h))
  have eo (t : I) : (Along.singleCart (U.cart g)).pullB ℚ d h (u t) = f.b t :=
    (u.map_apply (hu.pullBEquiv ℚ d h) t).symm
  have ec (t : I) : (relativeLeg b q).pullB ℚ d h (v t) = l.b t :=
    (v.map_apply (hv.pullBEquiv ℚ d h) t).symm
  have P' := P.of_cart (SFT.comm_baseChange b g) (SFT.comm_baseChange j g)
  have m := identity_pd P' (by exact ⟨a,by omega⟩) f l (by
    intro r t
    rw [← eo,← ec]
    exact (pair_cart P (SFT.comm_baseChange b g) (SFT.comm_baseChange j g) h _ _ _).trans
      (read r t))
  dsimp only
  rw [FitsMHS.frames hm hu h f eo,betti_along h ec]
  constructor
  · intro hx
    have a := middle_pd_flag f l P' e hx
    rw [m,one_mulVec] at a
    exact a
  · intro hx
    have a := middle_pd_weight f l P' e hx
    rw [m,one_mulVec] at a
    exact a
end
#print axioms identity_pd
#print axioms dual_read
end AbsoluteHodge.Bridge.Disk.Shore.Compact
