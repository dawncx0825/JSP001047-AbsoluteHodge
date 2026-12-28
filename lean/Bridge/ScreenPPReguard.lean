module
public import Bridge.ScreenPPRetune

/-! Transport the integral generating Hodge sections while preserving arithmetic invariance. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OrbitFrame
variable {n : Type} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {W : Hall} {C : Cage W} {V : HodgeSystem p C.W n}
local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)
local notation "dy" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])

lemma guard_vector (D : GL n ℤ) (v : n → ℤ) (R : Type) [Field R] [Algebra ℚ R] :
    (GeneralLinearGroup.map (algebraMap ℚ R) (gl D)).val *ᵥ
      (fun i => ((D.inv *ᵥ v) i : R)) = fun i => (v i : R) := by
  let B := GeneralLinearGroup.map (Int.castRingHom R) D
  have e : GeneralLinearGroup.map (algebraMap ℚ R) (gl D) = B := by ext; simp [B]
  have d : (fun i => ((D.inv *ᵥ v) i : R)) = B⁻¹.val *ᵥ fun i => (v i : R) := by
    unfold B
    rw [← map_inv]
    change _ = D.inv.map (Int.castRingHom R) *ᵥ _
    generalize D.inv = M
    ext i
    simp [Matrix.mulVec,dotProduct]
  rw [e,d,mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma reframe_guard (D : GL n ℤ) {v : n → ℤ} (h : (V.pull C.gate).Guards v) :
    ((reframe V (gl D)).pull C.gate).Guards (D.inv *ᵥ v) := by
  constructor
  · intro x y r
    let M := (V.pull C.gate).tr x y r
    let G := dy (gl D)
    let v' := fun i => ((D.inv *ᵥ v) i : ℚ_[p])
    have e : G.val *ᵥ v' = fun i => (v i : ℚ_[p]) := guard_vector D v _
    change (G⁻¹.val * M.val * G.val) *ᵥ v' = v'
    rw [← mulVec_mulVec,e,← mulVec_mulVec]
    have hv : M.val *ᵥ (fun i => (v i : ℚ_[p])) = fun i => (v i : ℚ_[p]) := h.invariant _ _ r
    rw [hv,← e,mulVec_mulVec,Units.inv_mul,one_mulVec]
  · intro x
    let v' := D.inv *ᵥ v
    refine ⟨isRationalPoint_pi_iff.mpr (fun i => isRationalPoint_iff.mpr ⟨(v' i : ℚ),by simp [v']⟩),?_⟩
    let X := (V.pull C.gate).fiber x
    let g := (betti (gl D)).val
    change (g *ᵥ (fun i => (v' i : ℂ))) ∈ X.W 0 ∧ (g *ᵥ (fun i => (v' i : ℂ))) ∈ X.F 0
    have eq : g *ᵥ (fun i => (v' i : ℂ)) = fun i => (v i : ℂ) := guard_vector D v _
    rw [eq]
    exact (h.hodge x).2

end AbsoluteHodge.Bridge.Disk
