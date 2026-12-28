module
public import Bridge.SeedFramedHall
public import Bridge.TateAffine
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! The same integral basis, including the specified arithmetic realization,
on the open part of the relative compactification. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
open PeriodBounds MarkedSystems GeometricFamilies
variable {W D : Hall} {I : Type} {i : ℤ}

theorem pulls_lattice {X : Cell (SchFT W.A)} {Y : Cell (SchFT D.A)}
    {b : Marking W I X i} {c : Marking D I Y i} {f : Pass D W}
    {g : Cell.Along Y X (Sp.map f.ψ)}
    (h : b.Lattice) (hg : g.IsCart) (e : b.PullsTo c f g) : c.Lattice := by
  intro t
  let a := f.seatOfEq (f.loc_lift t).symm
  let u := hg.pullBEquiv ℤ i a
  let v := hg.pullBEquiv ℚ i a
  have : IsScalarTower ℤ ℤ (Y.HB (D.seat (D.loc t)) ℚ i) := ⟨fun a b x => mul_smul a b x⟩
  refine (h (f.lift t)).transport (S := ℤ) (W := Y.HB (D.seat (D.loc t)) ℚ i)
    u (v.toLinearMap.restrictScalars ℤ) ?_ ?_ (fun j => (e t j).symm)
  · intro x
    exact g.postS_pullB i a (algebraMap ℤ ℚ).toAddMonoidHom x
  · rw [u.surjective.range_eq,Submodule.span_univ]

theorem framed_marking [Fintype I] [DecidableEq I]
    {Z : SchFT W.A} [Smooth Z.π] [IsAffine Z.X] {m : ℕ}
    {b : Marking W I (Cell.single Z) i} {R : HodgeSystem 2 W I}
    (dim : ∀ x, Z.π.rdim x = m) (hz : Compatible (Cell.single Z))
    (lat : b.Lattice) (rail : b.DefinesRail R) :
    ∃ (H : Hall) (f : Pass H W) (M : AffineCompactification H.A)
      (c : Marking H I (Cell.single M.U) i) (a : SFT.Cart (Sp.map f.ψ) M.U Z),
      f.Pointed ∧ Function.Injective H.a ∧ M.d = m ∧ IsAffine M.U.X ∧
      b.PullsTo c f (Cell.Along.singleCart a) ∧ c.Lattice ∧ c.DefinesRail (R.pull f) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨H,f,M,pt,inj,d,⟨a⟩⟩ := frame_hall Z dim
  have hc := Cell.Along.isCart_singleCart a
  obtain ⟨c,e⟩ := BettiMarkingLaws.pull b f _ hc
  have af : IsAffineHom M.U.π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb inferInstance
  exact ⟨H,f,M,c,a,pt,inj,d,isAffine_of_isAffineHom M.U.π,e,pulls_lattice lat hc e,
    MarkedGeneratorLaws.rail_pull hz hc e rail⟩

#print axioms pulls_lattice
#print axioms framed_marking
end AbsoluteHodge.Bridge.Affine
