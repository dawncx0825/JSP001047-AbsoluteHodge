module
public import Bridge.IsolateRows
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Sheets

/-! Restrict the dyadic arithmetic image to a change of Betti marking.
Only these rational matrices are needed for geometric descent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Isolate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ArithmeticOrbits

variable {W Z : Hall} {I : Type} [Fintype I] [DecidableEq I]

def Clears (u : I → ℚ) (w : I → ℤ) (d : ℚ) : Prop :=
  d ≠ 0 ∧ ∀ i, (w i : ℚ) = d * u i

omit [DecidableEq I] in
theorem clear_row (u : I → ℚ) : ∃ (w : I → ℤ) (d : ℚ), Clears u w d := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) u
  choose w hw using h
  refine ⟨w, (d.val : ℚ),?_,fun i => ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero d.property
  · simpa only [zsmul_eq_mul] using (show (w i : ℚ) = d.val • u i from hw i)

theorem clear_fixed {u : I → ℚ} {w : I → ℤ} {d : ℚ}
    (hd : Clears u w d) (T : GL I ℚ) (L : GL (Option I) ℚ)
    (hz : ∀ j, L.val none (some j) = 0)
    (hs : ∀ i j, L.val (some i) (some j) = T⁻¹.val j i)
    (hf : coords ℚ w ᵥ* L.val = coords ℚ w) : T.val *ᵥ u = u := by
  have e : T⁻¹.val *ᵥ u = u := by
    funext j
    apply mul_left_cancel₀ hd.1
    have h := congrFun hf (some j)
    simp only [vecMul,dotProduct,Fintype.sum_option,hz, mul_zero,zero_add,coords,hs,hd.2] at h
    simpa only [mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_comm (u _)] using h
  exact (congrArg (T.val *ᵥ ·) e).symm.trans (by rw [mulVec_mulVec,Units.mul_inv,one_mulVec])

theorem shift_fixed {M : ArithmeticSystem 2 W (Option I)} {F : Pass Z W} {w : I → ℤ}
    (hf : ∀ a ∈ Gamma M F, coords ℚ_[2] w ᵥ* a.val = coords ℚ_[2] w)
    (x y : Z.Mark) (e : Z.loc x = Z.loc y) :
    coords ℚ w ᵥ* (M.shift (F.lift x) (F.lift y) (F.overlaps e)).val = coords ℚ w := by
  have he := hf _ ⟨Z.moor x y (Z.dock e),rfl⟩
  rw [ArithmeticSystem.onAnchor_moor, ArithmeticSystem.tr_dock,
    ArithmeticSystem.pull_shift] at he
  have hc (j : Option I) : algebraMap ℚ ℚ_[2] (coords ℚ w j) = coords ℚ_[2] w j := by
    cases j <;> simp [coords]
  funext j
  apply (algebraMap ℚ ℚ_[2]).injective
  simpa only [vecMul,dotProduct,map_sum,map_mul,hc,GeneralLinearGroup.map_apply]
    using congrFun he j

end AbsoluteHodge.Bridge.OrbitFrame
