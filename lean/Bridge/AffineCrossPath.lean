module
public import Bridge.AffineCross
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Constancy of the product matrix, including at nongeneric marks.
Evaluate the two lifted classes over the same path as in Lefschetz/Stiff. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Betti Betti.SpaceOver
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1400000

theorem cross_path {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
    {D : C ⥤ SpaceOver B} {s : C(U,B)} {X Y : Cell C} {i j d : ℤ} (h : i+j=d)
    (a : X.Stiff D s) (b : Y.Stiff D s) (c : (X ⊗ Y).Stiff D s)
    {u v : U} (p : Path.Homotopic.Quotient u v)
    (x : X.HS (D ⋙ fiber (s u)) ℚ i) (y : Y.HS (D ⋙ fiber (s u)) ℚ j) :
    c.tr ℚ d p (crossS _ ℚ h x y) = crossS _ ℚ h (a.tr ℚ i p x) (b.tr ℚ j p y) := by
  induction p with | mk p =>
    obtain ⟨z,rfl,_⟩ := a.trPath_exists ℚ i p x
    obtain ⟨w,rfl,_⟩ := b.trPath_exists ℚ j p y
    rw [a.tr_path,b.tr_path,evS_def,evS_def,evS_def,evS_def,← natS_crossS,← natS_crossS]
    exact c.tr_path ..


variable {H : Hall} {X Y : Cell (SchFT H.A)} {i j d : ℤ} (h : i+j=d)
    {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] (a : Marking H I X i) (b : Marking H J Y j)
    (c : Marking H L (X ⊗ Y) d) {p : ℕ} [Fact p.Prime]
    {A : ArithmeticSystem p H I} {B : ArithmeticSystem p H J} {C : ArithmeticSystem p H L}

theorem cross_const (hx : Compatible X) (hy : Compatible Y) (hz : Compatible (X ⊗ Y))
    (s t : H.Mark) : crossMatrix h a b c s = crossMatrix h a b c t := by
  let := BettiMarkingLaws.holds
  let q : Path.Homotopic.Quotient s t := .mk (PathConnectedSpace.somePath s t)
  let z := q.map (H.seat.comp H.loc)
  have u := BettiMarkingLaws.solid hx
  have v := BettiMarkingLaws.solid hy
  have w := BettiMarkingLaws.solid hz
  have E := (Expresses.toMatrix_lift (a.b s) (b.b s) (c.b s) (crossB _ ℚ h)).map
    (w.tr ℚ d z).toLinearMap
  refine Expresses.unique ?_ (Expresses.toMatrix_lift (a.b t) (b.b t) (c.b t) (crossB _ ℚ h))
    (c.b t).linearIndependent
  refine (E.congr_right (fun l => BettiMarkingLaws.move w c q l)).congr_left ?_
  intro l
  exact (cross_path h u v w z (a.b s l.1) (b.b s l.2)).trans
    (congrArg₂ (fun x y => crossB _ ℚ h x y)
      (BettiMarkingLaws.move u a q l.1) (BettiMarkingLaws.move v b q l.2))

#print axioms cross_path
#print axioms cross_const
end AbsoluteHodge.Bridge.Affine
