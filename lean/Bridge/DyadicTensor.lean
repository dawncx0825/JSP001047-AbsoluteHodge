module
public import Bridge.DyadicPair
import ComparisonBridge.Full

/-! Transport of actual torsion classes over a chart before restriction
to the punctured base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Paired
open AlgebraicGeometry CategoryTheory Filter Topology Metric
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems Puiseux
open IteratedPeriods.Etale EtSite Cell Site OverPoint
open scoped TensorProduct
set_option maxHeartbeats 1900000
variable {R D B : Type} [CommRing R] [CommRing D] [CommRing B]
    [Algebra R D] [Algebra R B] {x : B →+* ℂ}
    {A : Cell (SchFT R)} {U : Cell (SchFT B)}
    (a : Along U A (Sp.map (algebraMap R B)))
    (l : U.Leg (Arch.toGeomPt (Sp.pt x)))
    {N : ℕ} [NeZero N] {i : ℤ}

local notation "W" => B ⊗[R] D
local notation "m" => algebraMap R B
local notation "j" => algebraMap R D
local notation "w" => algebraMap B (B ⊗[R] D)

def restrictClass (s : Sol (x.comp m) D)
    (b : (A.bch (Sp.map j)).Het (ZMod N) i) : l.cell.Het (ZMod N) i :=
  ((A.isCart_bc _).lift (l.arrow.comp a) (Sp.map s.toRingHom)
    (by
      change _ = Sp.map x ≫ Sp.map m
      rw [← Sp.map_comp, ← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext s.commutes))).pullHet (ZMod N) i b

abbrev chartLift (s : Sol (x.comp m) D) :
    (Arch.toGeomPt (Sp.pt x)).Lift (Sp.map w) :=
  Lift.ofRing s.extendTensor.toRingHom
    ((RingHom.ext s.extendTensor.commutes).trans (Sp.toRingHom_pt x).symm)

abbrev right (B D : Type) [CommRing B] [CommRing D] [Algebra R B] [Algebra R D] :=
  (Algebra.TensorProduct.includeRight : D →ₐ[R] B ⊗[R] D).toRingHom

theorem chart_square :
    Sp.map (right (R := R) B D) ≫ Sp.map j = Sp.map w ≫ Sp.map m := by
  rw [← Sp.map_comp,← Sp.map_comp]
  refine congrArg Sp.map (RingHom.ext fun c => ?_)
  exact (Algebra.TensorProduct.includeRight.commutes c).trans (IsScalarTower.algebraMap_apply R B W c)

theorem chart_endpoint (s : Sol (x.comp m) D) :
    (chartLift s).hom ≫ Sp.map (right (R := R) B D) = Sp.map s.toRingHom := by
  change Sp.map s.extendTensor.toRingHom ≫ _ = _
  rw [← Sp.map_comp]
  exact congrArg Sp.map
    (congrArg Sol.toRingHom ((Sol.tensorEquiv (σ := x)).apply_symm_apply s))

theorem common {S : Setting B} {σ : ℂ →+* ℂ} {s t : Sol (x.comp m) D}
    (e : Follows S S σ s.extendTensor.toRingHom t.extendTensor.toRingHom)
    (b : (A.bch (Sp.map j)).Het (ZMod N) i) :
    CommonClass S σ l N i (restrictClass a l s b) (restrictClass a l t b) := by
  let P := U.bch (Sp.map w)
  let v := U.bc (Sp.map w)
  let d := (A.isCart_bc (Sp.map j)).lift (v.comp a) _ (chart_square (R := R) (B := B) (D := D))
  let z := d.pullHet (ZMod N) i b
  let leg (s : Sol (x.comp m) D) :=
    (U.isCart_bc (Sp.map w)).lift l.arrow (chartLift s).hom (chartLift s).fac
  have hv (s : Sol (x.comp m) D) : (leg s).base ≫ v.base = l.arrow.base :=
    (U.isCart_bc (Sp.map w)).lift_base _ _ _
  have read (s : Sol (x.comp m) D) :
      (leg s).pullHet (ZMod N) i z = restrictClass a l s b := by
    unfold z restrictClass
    rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ (chart_endpoint s)]
    apply congrArg (fun r : Along _ _ _ => r.pullHet (ZMod N) i b)
    apply (A.isCart_bc _).hom_ext
    unfold d
    rw [Along.comp'_base, Category.assoc, Along.IsCart.lift_base, Along.IsCart.lift_base]
    simp only [Along.comp,Along.comp'_base,← Category.assoc,hv]
  refine ⟨W,inferInstance,inferInstance,chartLift s,chartLift t,P,v,leg s,leg t,z,
    ?_,U.isCart_bc _,hv s,hv t,read s,read t⟩
  unfold chartLift
  rw [Lift.rv_ofRing,Lift.rv_ofRing]
  exact e

theorem spread {c : R →+* ℂ} {Z : Cell (SchFT ℂ)}
    {d : Along Z A (Sp.map c)} (hd : d.IsCart) (hp : ∀ i, IsProper (A.X i).π)
    (z : Z.Het (ZMod N) i) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R L) (_ : Algebra.Etale R L)
      (y : L →+* ℂ) (hy : y.comp (algebraMap R L) = c)
      (b : (A.bch (Sp.map (algebraMap R L))).Het (ZMod N) i),
      ((A.isCart_bc _).lift d (Sp.map y) ((Sp.map_comp ..).symm.trans (congrArg Sp.map hy))).pullHet
        (ZMod N) i b = z := by
  let := EtCellPBC.assembled.{0}
  obtain ⟨L, _, j', hj, g, e, b, hb⟩ :=
    EtCellPBC.spread hd hp (R := ZMod N) isOfFinAddOrder_of_finite z
  obtain ⟨j',rfl⟩ : ∃ t, Sp.map t = j' := ⟨_,Sp.map_pre j'⟩
  obtain ⟨y,rfl⟩ : ∃ t, Sp.map t = g := ⟨_,Sp.map_pre g⟩
  let := j'.toAlgebra
  have h : y.comp j' = c := Function.LeftInverse.injective Sp.pre_map ((Sp.map_comp ..).trans e)
  have he : Algebra.Etale R L := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hj)
  exact ⟨L,inferInstance,inferInstance,he,y,h,b,hb⟩

#print axioms common
#print axioms spread
end AbsoluteHodge.Bridge.Disk.Shore.Paired
