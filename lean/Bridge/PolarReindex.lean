module
public import Bridge.PolarKronecker
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems
open scoped Kronecker

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {V : HodgeSystem p W I} {U : HodgeSystem p W J}

def repeatComplex (I J : Type) [Unique J] : (I → ℂ) ≃ₗ[ℂ] (I × J → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodUnique I J)

def repeatMatrix (I J : Type) [DecidableEq I] : Matrix (I × J) I ℂ :=
  .of (fun i j => if i.1 = j then 1 else 0)

omit [Fintype J] [DecidableEq J] in
theorem repeat_lin : (repeatMatrix I J).mulVecLin = (repeatComplex I J).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  change (repeatMatrix I J *ᵥ x) i = x i.1
  simp [mulVec,dotProduct,repeatMatrix]

variable {M : MHS I} {N : MHS J}

theorem repeat_morphism (h : N.W 0 = ⊤ ∧ N.F 0 = ⊤) :
    M.IsHom (M.tens N) (repeatMatrix I J) := by
  have eq (x : I → ℂ) : repeatComplex I J x = vecTensor x (1 : J → ℂ) := by
    funext i
    change x i.1 = _
    simp
  constructor
  · apply isRationalPoint_matrix_iff_range.mpr
    refine ⟨.of (fun i j => if i.1 = j then (1:ℚ) else 0),?_⟩
    ext i j
    simp [repeatMatrix]
  · intro w
    rw [repeat_lin]
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe,eq]
    change vecTensor x (1 : J → ℂ) ∈ convSub vecTensor M.W N.W w
    have ho : (1 : J → ℂ) ∈ N.W 0 := by rw [h.1]; exact Submodule.mem_top
    apply le_convSub vecTensor M.W N.W (add_zero w)
    exact Submodule.apply_mem_map₂ vecTensor hx ho
  · intro w
    rw [repeat_lin]
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe,eq]
    change vecTensor x (1 : J → ℂ) ∈ convSub vecTensor M.F N.F w
    have ho : (1 : J → ℂ) ∈ N.F 0 := by rw [h.2]; exact Submodule.mem_top
    apply le_convSub vecTensor M.F N.F (add_zero w)
    exact Submodule.apply_mem_map₂ vecTensor hx ho

theorem repeat_filtrations (M : MHS I) (h : N.W 0 = ⊤ ∧ N.F 0 = ⊤) (k : ℤ) :
    (M.tens N).W k = (M.W k).map (repeatComplex I J).toLinearMap ∧
    (M.tens N).F k = (M.F k).map (repeatComplex I J).toLinearMap := by
  have f := repeat_morphism (M := M) h
  have w := f.strictW k
  have a := f.strictF k
  have hr : (repeatComplex I J).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (repeatComplex I J).surjective
  rw [repeat_lin,hr,top_inf_eq] at w a
  exact ⟨w.symm,a.symm⟩

end AbsoluteHodge.Bridge.Disk
