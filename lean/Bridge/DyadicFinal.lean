module
public import Bridge.DyadicMatrix

/-! Arithmetic comparison for the tubular specialization and its primitive quotient. -/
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

open Groups Matrix RankTest.Tate
set_option synthInstance.maxHeartbeats 200000

local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
variable {I : Type} [Fintype I] [DecidableEq I]
    (b : Marking W I (single M.U) M.d)
    (X : HodgeSystem 2 W (I × Unit))
    (N : Nearby.Extension (overMark M W.zero).special M.d)

theorem special_entry (sp : Before (i := (M.d : ℤ)) A) (j : I × Unit) (u : Fin (Q₀).rank) :
    specialized M b rfl sp (u,()) j = sp (centerVector b j) (u,()) := by
  rw [specialized,LinearMap.toMatrix'_apply]
  rfl

theorem full_ar (hc : A.CenterArithmetic b X) :
    ∀ᶠ z in J₀, ∃ hx : portion (Q₀).main (tubeDomain A N) (A.pin z),
      ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
        (r : (C₀).W.Route (A.pin z) (A.pin z)),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      ((V₀).tr (A.pen z) (A.pen z) r).val *
        (specialized M b rfl (specializeAt A N (x := A.pen z) hx)).map (algebraMap ℚ ℚ_[2]) =
      (specialized M b rfl (specializeAt A N (x := A.pen z) hx)).map (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val := by
  obtain ⟨δ,pos,small,hd⟩ := covered A N
  filter_upwards [near_sector pos,eventually_all.mpr (fun j => A.tube_columns N (centerVector b j))]
    with z hz cols
  have good : (C₀).Good (D₀).zero z := lt_of_lt_of_le hz small
  let l := A.defaultLeg z
  refine ⟨hd z hz,fun σ k r hr => A.square b X good l σ k r hr hc _ ?_⟩
  intro j
  simp only [Matrix.map_apply,A.special_entry]
  exact cols j (hd z hz) l

theorem projected_ar (hc : A.CenterArithmetic b X) :
    ∀ᶠ z in J₀, ∃ hx : portion (Q₀).main (tubeDomain A N) (A.pin z),
      ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
        (r : (C₀).W.Route (A.pin z) (A.pin z)),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      (A.B.V.tr (A.pen z) (A.pen z) r).val *
        (specialized M b rfl (projectSpecial A (specializeAt A N (x := A.pen z) hx))).map
          (algebraMap ℚ ℚ_[2]) =
      (specialized M b rfl (projectSpecial A (specializeAt A N (x := A.pen z) hx))).map
          (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val := by
  filter_upwards [A.full_ar b X N hc] with z hz
  obtain ⟨hx,h⟩ := hz
  refine ⟨hx,fun σ k r hr => ?_⟩
  rw [special_product,Matrix.map_mul,← Matrix.mul_assoc,A.B.out.ar,
    Matrix.mul_assoc,h σ k r hr,Matrix.mul_assoc]

#print axioms full_ar
#print axioms projected_ar
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
