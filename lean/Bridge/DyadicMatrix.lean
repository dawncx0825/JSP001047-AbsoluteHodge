module
public import Bridge.DyadicTube
public import Bridge.ReadingSource
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Reading a twisted intertwining equation in the actual arithmetic marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial Analytic
attribute [local instance] AnRegular.assembled ZigComparison.assembled ArtinKit.assembled Ramified.clockAlg
set_option maxHeartbeats 2200000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)
local notation "D₀" => A.Q.H
local notation "C₀" => A.Q.C
local notation "T₀" => A.Q.T
local notation "H₀" => A.Q.rail.toDefinesArithmeticTransport.ready
local notation "J₀" => comap Complex.im atTop
namespace PencilModel

open Groups Matrix RankTest.Tate Module
set_option synthInstance.maxHeartbeats 200000

theorem twisted_entries {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {V : Type*} [AddCommGroup V] [Module ℚ_[2] V] (e : Basis J ℚ_[2] V)
    (B : Matrix (J × Unit) I ℚ_[2]) (R : GL I ℚ_[2]) (G : GL J ℚ_[2]) (D : GL Unit ℚ_[2])
    (E : V →ₗ[ℚ_[2]] V) (he : ∀ j, E (e j) = ∑ k, G.val k j • e k)
    (eq : ∀ i, D.val () () • E (∑ j, B (j,()) i • e j) =
      ∑ k, R.val k i • ∑ j, B (j,()) k • e j) :
    (glTens (G,D)).val * B = B * R.val := by
  apply Matrix.ext
  rintro ⟨j,⟨⟩⟩ i
  have h := congrArg (e.coord j) (eq i)
  simp only [map_sum,map_smul,he] at h
  simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
    Finset.mul_sum, mul_assoc,mul_comm] at h
  simpa [Matrix.mul_apply,Fintype.sum_prod_type,glTens_val,
    mul_assoc,mul_comm,mul_left_comm] using h

local notation "Y" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "m₀" => A.Q.m
variable {I : Type} [Fintype I] [DecidableEq I]
    (b : Marking W I (single M.U) M.d)
    (X : HodgeSystem 2 W (I × Unit))
    {z : ℂ} (hz : A.Q.C.Good A.Q.H.zero z) (l : A.stalkAt z)
    (σ : ℂ ≃+* ℂ) (k : ∀ t, σ (A.Q.H.loc A.Q.H.zero t) = A.Q.H.loc A.Q.H.zero t)
    (r : A.Q.C.W.Route (A.pin z) (A.pin z))
    (hr : Transports (A.Q.C.setting A.Q.H.zero z) (A.Q.C.setting A.Q.H.zero z) σ.toRingHom r)

include hz hr in
theorem twist_eq :
    (HodgeSystem.tate 2 A.Q.C.W a).tr (A.pen z) (A.pen z) r =
    (HodgeSystem.tate 2 (D₀) a).tr A.Q.H.zero A.Q.H.zero (A.Q.H.via σ.toRingHom k) := by
  have h := (character_reach (T₀) (ArithmeticSystem.powers 2 (D₀) Unit a)).via
    A.Q.H.zero z hz A.Q.H.zero z hz σ.toRingHom k r hr
  rw [ArithmeticSystem.pull_powers] at h
  exact h

include hz hr in
theorem square (hc : A.CenterArithmetic b X)
    (B : Matrix (Fin (Q₀).rank × Unit) (I × Unit) ℚ_[2])
    (col : ∀ j, (A.specTower l M.d).rat (A.centralET M.d (centerVector b j)) =
      ∑ u, B (u,()) j • (m₀).et 2 (A.pen z) l u) :
    ((Y).tr (A.pen z) (A.pen z) r).val * B =
      B * ((X.pull A.route).dual.tr A.Q.H.zero A.Q.H.zero (A.Q.H.via σ.toRingHom k)).val := by
  let := BettiMarkingLaws.holds
  obtain ⟨e,he,_⟩ := BettiMarkingLaws.basis 2 (m₀) (A.pen z) l
  let E := ((H₀).transportTower 2 M.d l l r).rat
  let G := (Q₀).R.tr (A.pen z) (A.pen z) r
  let D := (HodgeSystem.tate 2 A.Q.C.W a).tr (A.pen z) (A.pen z) r
  let R := (X.pull A.route).dual.tr A.Q.H.zero A.Q.H.zero (A.Q.H.via σ.toRingHom k)
  have et (j) : E ((m₀).et 2 (A.pen z) l j) =
      ∑ u, G.val u j • (m₀).et 2 (A.pen z) l u :=
    (Q₀).rail.toDefinesArithmeticTransport.tr _ _ r l l j
  apply twisted_entries e B R G D E
  · rw [he]; exact et
  intro j
  have f := congrArg (A.specTower l M.d).rat (hc σ k j)
  rw [map_smul,← A.et_exchange hz l σ k r hr,← A.twist_eq hz σ k r hr] at f
  simp only [map_sum,map_smul,col] at f
  simp only [he,map_sum,map_smul]
  exact f

#print axioms square
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
