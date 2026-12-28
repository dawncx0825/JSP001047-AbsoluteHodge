module
public import Bridge.OrbitRealShoreGeneric

/-! A comparison for the untwisted full cohomology on one branch suffices for the twisted primitive quotient along all routes. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

    {V : HodgeSystem p C.W I} {A : HodgeSystem p H I} {R : HodgeSystem p H J}
    {K : Type} [Fintype K] [DecidableEq K] {Y : HodgeSystem p C.W K}
open Groups
open scoped Kronecker

theorem projected_transport (h : T.Reach V.toArithmeticSystem A.toArithmeticSystem)
    {s : H.Mark} (hs : Function.Injective (H.loc s)) {z : ℂ} (hz : C.Good s z)
    {d : ℤ} (f : (Y.tensor (HodgeSystem.tate p C.W d)).Map V)
    (B : Matrix K J ℚ)
    (test : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (H.loc s a) = H.loc s a)
      (b : C.W.Route (C.W.loc (T.atZ s z)) (C.W.loc (T.atZ s z))),
      Transports (C.setting s z) (C.setting s z) σ.toRingHom b →
      (Y.tr (T.atZ s z) (T.atZ s z) b).val * B.map (algebraMap ℚ ℚ_[p]) =
      B.map (algebraMap ℚ ℚ_[p]) * (R.tr s s (H.via σ.toRingHom k)).val)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (A.tr x y r).val * (f.β * (B ⊗ₖ (1 : Matrix Unit Unit ℚ))).map (algebraMap ℚ ℚ_[p]) =
      (f.β * (B ⊗ₖ (1 : Matrix Unit Unit ℚ))).map (algebraMap ℚ ℚ_[p]) *
      ((R.tensor (HodgeSystem.tate p H d)).tr x y r).val := by
  refine generic_transport h hs hz _ ?_ x y r
  intro σ k b hb
  rw [Matrix.map_mul,← Matrix.mul_assoc,f.ar,Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  have a := (character_reach T (ArithmeticSystem.powers p H Unit d)).via s z hz s z hz σ.toRingHom k b hb
  rw [ArithmeticSystem.pull_powers] at a
  simp only [map_kron,HodgeSystem.tensor_toArithmeticSystem,ArithmeticSystem.tensor_tr]
  exact (msq_tens (test σ k b hb).symm (by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul]
    exact congrArg Units.val a.symm)).symm

end AbsoluteHodge.Bridge.Disk.Shore
