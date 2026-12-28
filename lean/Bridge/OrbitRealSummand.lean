module
public import Bridge.OrbitRealContinuation

/-! Geometric shifts on any Hodge summand of the Tate-twisted
absolute cohomology. The matrix relation is deduced from arithmetic
transport at the dock. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Groups PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves

variable {W : Hall} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p W I} {R : HodgeSystem p W J}

theorem commutes (f : V.Map R) (s t : W.Mark) (e : W.loc s = W.loc t) :
    (R.shift s t e).val * f.β = f.β * (V.shift s t e).val := by
  have h := f.ar s t (W.dock e)
  rw [ArithmeticSystem.tr_dock,ArithmeticSystem.tr_dock] at h
  apply Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul]
  exact h

variable {q : ℤ} (f : V.Map (R.tensor (HodgeSystem.tate p W q)))

def narrow : Matrix J I ℚ := f.β.submatrix (fun i => (i,())) id

theorem narrow_inj (hf : f.Mono) : Function.Injective (narrow f).mulVec := by
  intro x y h
  apply hf
  apply funext
  rintro ⟨j,⟨⟩⟩
  exact congrFun h j

theorem commutes_narrow (s t : W.Mark) (e : W.loc s = W.loc t) :
    (R.shift s t e).val * narrow f = narrow f * (V.shift s t e).val := by
  ext i j
  have h := congrArg (fun M : Matrix (J × Unit) I ℚ => M (i,()) j) (commutes f s t e)
  change ((glTens (R.shift s t e,(1 : GL Unit ℚ))).val * f.β) (i,()) j = _ at h
  simpa [narrow,mul_apply,Fintype.sum_prod_type,glTens_val] using h

end AbsoluteHodge.Bridge.Disk.Projection
