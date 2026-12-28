module
public import Bridge.BasisPure

/-! The weight of the effective panel includes the final twist. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec PeriodBounds.MarkedSystems
open PeriodBounds.FlagInterpolation OrbitFrame

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {M : MHS I} {N : MHS J} {a : ℤ}

theorem single_step (p : ℤ) : SingleWeight (MHS.step Unit p) (p+p) := fun _ => rfl

theorem SingleWeight.twist (h : SingleWeight M a) (p : ℤ) :
    SingleWeight (M.tens (MHS.step Unit p)) (a + (p+p)) := by
  intro i
  change convSub vecTensor M.W (MHS.step Unit p).W i = _
  split
  · rename_i hle
    apply top_unique
    intro v _
    have hv : atUnit v ∈ M.W (i-(p+p)) := by rw [h,ite_eq_left (by omega)]; trivial
    have ht : (1 : Unit → ℂ) ∈ (MHS.step Unit p).W (p+p) := by
      rw [single_step p _,ite_eq_left le_rfl];trivial
    have hs := apply_mem_convSub (A := M.W) (B := (MHS.step Unit p).W) vecTensor hv ht
    have e : vecTensor (atUnit v) (1 : Unit → ℂ) = v := by
      ext1 ⟨i,⟨⟩⟩
      simp [atUnit]
    rwa [e,sub_add_cancel] at hs
  · rename_i hlt
    apply bot_unique
    apply convSub_le
    intro x y b
    apply Submodule.map₂_le.mpr
    intro u hu v hv
    by_cases e : a ≤ x
    · rw [single_step p _,ite_eq_right (by omega),Submodule.mem_bot] at hv
      rw [hv,map_zero]
      exact zero_mem _
    · rw [h,ite_eq_right e,Submodule.mem_bot] at hu
      rw [hu,map_zero,LinearMap.zero_apply]
      exact zero_mem _

variable {X : Panel 2 W I} {s : W.Mark} {p : ℤ}
theorem single_row (h : SingleWeight (X.fiber s) (2*p)) :
    SingleWeight ((rowPanel X p).fiber s) 0 := by
  have t := (h.twist (-p)).dual
  rw [show -(2*p+(-p + -p)) = 0 by omega] at t
  exact ((show SingleWeight (MHS.step Unit (-0)) 0 by simpa using single_step 0).sum t).renumber (rowNumbers I)

theorem single_raised (h : SingleWeight (X.fiber s) (2*p)) :
    AdaptedWeight ((raised (rowPanel X p) p).fiber s) (fun _ => 2*p) := by
  have t := (single_row h).twist (-(-p))
  rw [show 0+(- -p + - -p) = 2*p by omega] at t
  exact (t.renumber (Equiv.prodUnique _ Unit)).adapted

end AbsoluteHodge.Bridge.Disk
