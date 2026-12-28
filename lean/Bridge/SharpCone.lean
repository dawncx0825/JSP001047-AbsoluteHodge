module
public import Bridge.SharpIncidence

/-! The incidence space of a homogeneous linear system contracts along
its coefficient coordinate. This supplies ambient surjectivity directly. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
variable {W : Hall} {M : AffineCompactification W.A} {κ : Type} [Fintype κ]
    (d : Option κ → (ambient M).X.Raw)
open scoped unitInterval

abbrev cone (W : Hall) (M : AffineCompactification W.A) (d : Option κ → (ambient M).X.Raw) :=
  {p : (ambient M).pt (W.seat W.a) × Arc.Space κ |
    sectionValue (W := W) (ambient M) d p.2 p.1.val = 0}

def footprint : C(cone W M d,(ambient M).pt (W.seat W.a)) :=
  ⟨fun x => x.val.1,continuous_subtype_val.fst⟩

theorem scale_eval (v : Arc.Space κ) (c : ℂ) (z : (ambient M).X.pt ℂ) :
    sectionValue (W := W) (ambient M) d (c • v) z =
      c * sectionValue (W := W) (ambient M) d v z := by
  unfold sectionValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  cases i <;> rfl

def zeroLift : C((ambient M).pt (W.seat W.a),cone W M d) where
  toFun y := ⟨(y,0),by
    change sectionValue (W := W) (ambient M) d 0 y.val = 0
    have e := scale_eval (W := W) (M := M) d 0 0 y.val
    rw [zero_smul,zero_mul] at e
    exact e⟩
  continuous_toFun := by fun_prop

theorem cone_surjective (i : ℤ) :
    Function.Surjective (pullH ℚ (footprint (W := W) (M := M) d) i) := by
  let h : C(I × cone W M d,cone W M d) :=
    ⟨fun p => ⟨(p.2.val.1,((p.1.val : ℝ) : ℂ) • p.2.val.2),by
      change sectionValue (W := W) (ambient M) d _ _ = 0
      rw [scale_eval]
      exact mul_eq_zero_of_right _ p.2.property⟩,by fun_prop⟩
  have hh : ((zeroLift (W := W) (M := M) d).comp (footprint d)).Homotopic (.id _) := by
    refine ⟨h,fun z => Subtype.ext ?_,fun z => Subtype.ext ?_⟩
    · exact Prod.ext rfl (by simp [h,zeroLift])
    · exact Prod.ext rfl (by simp [h])
  intro v
  exact ⟨pullH ℚ (zeroLift (W := W) (M := M) d) i v,by
    rw [← pullH_comp_apply,pullH_eq_of_homotopic ℚ hh,pullH_id,LinearMap.id_apply]⟩

#print axioms cone_surjective
end AbsoluteHodge.Bridge.Affine.Pencil
