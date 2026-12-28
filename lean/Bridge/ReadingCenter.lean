module
public import Bridge.ReadingMarked
public import Bridge.CornerCarries
public import Bridge.ReadingSource

/-! The middle dual columns on the actual central fibre. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))
local notation "F₀" => overMark M W.zero
open RankTest RankTest.Tate
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000

theorem central_arithmetic {a : ℕ} (ha : 2*(a:ℤ) = (M.d:ℤ))
    (b : Marking W I (single M.U) M.d)
    (R : HodgeSystem 2 W I) (hr : b.DefinesRail R) (A : PencilModel W M a) :
    A.CenterArithmetic b (middleTwist R a) := by
  intro σ k j
  obtain ⟨N,hN,m⟩ := marked_central M b rfl ha R hr A σ k
  let x := fun t => columns M b rfl W.zero (Pi.single t 1)
  have h := A.carries_central σ k (pointed_fix A.route A.pointed σ k) x hN
  have he (u : I × Unit) : PencilModel.centerVector b u = x u.1 := by
    rcases u with ⟨u,⟨⟩⟩
    unfold PencilModel.centerVector x
    congr 1
    funext t
    simp [Pi.single_apply]
  rw [he,h.eq,m,Finset.smul_sum,Fintype.sum_prod_type]
  simp only [he,Matrix.smul_apply,smul_eq_mul,inflate,Matrix.of_apply,smul_smul,
    Fintype.sum_unique]

#print axioms central_arithmetic
end AbsoluteHodge.Bridge.Affine.Pencil
