module
public import Bridge.OrbitRealGenerate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-! A nonzero rational map of Hodge systems, viewed as a tensor with
the dual of its source, gives an integral arithmetic Hodge section.
No extension of a scalar or trivialization of the target is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OrbitFrame
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {W : Hall} {p : ℕ} [Fact p.Prime]
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {V : HodgeSystem p W I} {U : HodgeSystem p W J}
    (f : V.Map U)

theorem guards_map {v : I × J → ℤ} {d : ℚ} (hc : Clears f.β.vec v d) :
    (V.dual.tensor U).Guards v where
  invariant x y r := by
    have eq : (fun i => (v i : ℚ_[p])) =
        (d : ℚ_[p]) • (f.β.map (algebraMap ℚ ℚ_[p])).vec := by
      funext i
      change (v i : ℚ_[p]) = (d : ℚ_[p]) * algebraMap ℚ ℚ_[p] (f.β.vec i)
      simpa using congrArg (algebraMap ℚ ℚ_[p]) (hc.2 i)
    rw [eq,mulVec_smul]
    exact congrArg (fun w => (d : ℚ_[p]) • w)
      ((glTens_dual_vec_iff _ _ _ _).mpr (f.ar x y r).symm)
  hodge x := by
    have hm : ((V.fiber x).dual.tens (U.fiber x)).IsHodge
        (fun i => (f.β.vec i : ℂ)) := by
      change ((V.fiber x).dual.tens (U.fiber x)).IsHodge (f.β.map (algebraMap ℚ ℂ)).vec
      rw [MHS.isHodge_iff_action]
      refine ⟨isRationalPoint_pi_iff.mpr (fun i => isRationalPoint_iff.mpr ⟨f.β.vec i,by simp [vec]⟩),fun a => ?_⟩
      rw [MHS.tens_action,MHS.dual_action,glTens_dual_vec_iff]
      exact (f.morph x).comm a
    exact ⟨isRationalPoint_pi_iff.mpr (fun i => isRationalPoint_iff.mpr ⟨(v i : ℚ),by simp⟩),
      hodge_cleared hc hm.2.1,hodge_cleared hc hm.2.2⟩

theorem guards_nonzero (hf : f.β ≠ 0) :
    ∃ v, (V.dual.tensor U).Guards v ∧ v ≠ 0 := by
  obtain ⟨v,d,h⟩ := clear_row f.β.vec
  refine ⟨v,guards_map f h,fun he => hf ?_⟩
  subst v
  ext i j
  have hz : d * f.β i j = 0 := (h.2 (j,i)).symm.trans (Int.cast_zero)
  exact (mul_eq_zero.mp hz).resolve_left h.1

end AbsoluteHodge.Bridge.Disk
