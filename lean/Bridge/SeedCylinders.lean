module
public import Bridge.SeedCylinderSNC
public import Bridge.TateAffine
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! The explicit repeated compactification by projective lines, with the new zero
and infinity divisors at every stage, realizes the negative Tate twist. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate.CompactRow
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies IteratedPeriods
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I]

theorem gm (W : Hall) : Piece (Gm W.A) 1 (line W (-1)) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨f,_⟩ := from_point W
  have h := gm_piece (K := W.E)
  obtain ⟨n,m,R,r⟩ := chooseRail (numberPoint W.E) 2 _ 1 h.1
  have hc := Cell.Along.isCart_singleCart (Gm.cart (Sp.map f.ψ))
  obtain ⟨b,k⟩ := BettiMarkingLaws.pull m f _ hc
  have u := MarkedGeneratorLaws.rail_pull h.1 hc k r
  have a := smaller (Piece.of_rail (h.1.pull hc) u) ((h.2 n m R r).pull f)
  simp only [line,HodgeSystem.tate,HodgeSystem.pull_powers] at a
  exact a

variable {R : Type} [CommRing R] (M : AffineCompactification R)

def cylinders : ℕ → AffineCompactification R
  | 0 => M
  | k+1 => Pencil.compact (cylinders k)

theorem dimension (k : ℕ) : (cylinders M k).d = M.d + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (cylinders M k).d + 1 = _
    rw [ih]
    omega

theorem affine (h : IsAffine M.U.X) (k : ℕ) : IsAffine (cylinders M k).U.X := by
  induction k with
  | zero => exact h
  | succ k ih => exact Pencil.affine (cylinders M k) ih

variable {M : AffineCompactification W.A} {A : HodgeSystem 2 W I} {i : ℤ}

theorem torus_piece (h : Piece M.U i A) (k : ℕ) :
    Piece (cylinders M k).U (i+k) (A.tensor (line W (-(k:ℤ)))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,neg_zero]
    have a : (A.tensor (line W 0)).SQ A :=
      (HodgeSystem.ReindexedSystem.swap _ _).mono.sq.trans
        (HodgeSystem.ReindexedSystem.unit A).mono.sq
    exact smaller h a
  | succ k ih =>
    have c : Compatible (Cell.single ((cylinders M k).U.prod (Gm W.A))) :=
      Compatible.single (cylinders M (k+1)).toSnPair
    have q := ih.prod (gm W) (show i+(k:ℤ)+1 = i+((k+1:ℕ):ℤ) by omega) c
    refine smaller q ?_
    rw [show -((k+1:ℕ):ℤ) = -(k:ℤ) + (-1) by omega]
    exact split_right _ _ _

theorem torus_twist {a : ℕ} (h : Piece M.U (2*(a:ℤ)) A) (e : ℕ)
    {n : ℕ} {b : Marking W (Fin n) (Cell.single (cylinders M (2*e)).U) (2*((a+e:ℕ):ℤ))}
    {U : HodgeSystem 2 W (Fin n)} (u : b.DefinesRail U) :
    ((middleTwist A a).tensor (line W (-(e:ℤ)))).SQ (middleTwist U (a+e)) := by
  have t := torus_piece (M := M) h (2*e)
  rw [show 2*(a:ℤ)+((2*e:ℕ):ℤ) = 2*((a+e:ℕ):ℤ) by omega] at t
  refine (collapse A a (-(e:ℤ))).trans ?_
  rw [show (a:ℤ) + -(e:ℤ) = -((2*e:ℕ):ℤ) + ((a+e:ℕ):ℤ) by omega]
  exact (split_right A _ _).trans ((t.2 n b U u).tensor (HodgeSystem.SQ.refl _))

#print axioms gm
#print axioms torus_twist
end AbsoluteHodge.Bridge.RankTest.Tate.CompactRow
