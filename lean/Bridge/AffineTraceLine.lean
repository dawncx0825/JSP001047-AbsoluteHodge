module
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Seed
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Cancel the trace line in a dual specialization without choosing a
horizontal trivialization of its arithmetic character. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Kronecker
set_option maxHeartbeats 1200000
variable {W : Hall} {p : ℕ} [Fact p.Prime]
    {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq K] [Fintype K]


variable [Unique J]
def copyLine (I J : Type) [DecidableEq I] : Matrix ((I × J) × J) I ℚ :=
  of fun i k => (1 : Matrix I I ℚ) i.1.1 k

theorem line_comm {F : Type} [Field F] [Algebra ℚ F]
    (A : GL I F) (B : GL J F) :
    (glTens (glDual (glTens (A,B)), B)).val * (copyLine I J).map (algebraMap ℚ F) =
      (copyLine I J).map (algebraMap ℚ F) * (glDual A).val := by
  have hb : B⁻¹.val default default * B.val default default = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix J J F => M default default) B.inv_val
  ext ⟨⟨i,j⟩,l⟩ k
  rw [show j = default from Subsingleton.elim ..,show l = default from Subsingleton.elim ..]
  simp [copyLine,Matrix.mul_apply,Fintype.sum_prod_type,glTens_val,glDual_val,
    ← map_inv,Matrix.one_apply,mul_assoc]
  simp at hb
  simp [hb]

def cancelLine (X : HodgeSystem p W I) (R : HodgeSystem p W J) :
    X.dual.Map ((X.tensor R).dual.tensor R) where
  β := copyLine I J
  ar s t r := line_comm (X.tr s t r) (R.tr s t r)
  morph s := isHom_of_intertwine _ fun u => by
    simp only [HodgeSystem.tensor_fiber,HodgeSystem.dual_fiber,MHS.tens_action,MHS.dual_action]
    exact (line_comm ((X.fiber s).action u) ((R.fiber s).action u)).symm

theorem cancelLine_mono (X : HodgeSystem p W I) (R : HodgeSystem p W J) :
    (cancelLine X R).Mono := by
  intro x y e
  funext i
  simpa [cancelLine,copyLine,mulVec,dotProduct,Matrix.one_apply] using
    congrFun e ((i,default),default)

theorem seed_from_trace {X : HodgeSystem p W I} {R : HodgeSystem p W J}
    {A : HodgeSystem p W K} (seed : (A.dual.tensor R).Seeded)
    (sq : (X.tensor R).SQ A) : X.dual.Seeded :=
  seed.of_sq ((cancelLine_mono X R).sq.trans (sq.dual.tensor (.refl R)))

#print axioms seed_from_trace
end AbsoluteHodge.Bridge.Disk.Shore
