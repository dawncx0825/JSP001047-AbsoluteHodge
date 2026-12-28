module
public import Bridge.KernelSplit
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]

structure KernelLattice (A : Matrix J I ℚ) (K : Type) [DecidableEq K] [Fintype K] where
  i : Matrix I K ℤ
  l : Matrix K I ℤ
  retract : l * i = 1
  range : (i.map (algebraMap ℤ ℚ)).mulVecLin.range = A.mulVecLin.ker

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem cast_times (A : Matrix J I ℤ) (x : I → ℤ) :
    A.map (algebraMap ℤ ℚ) *ᵥ (fun j => (x j : ℚ)) = fun j => ((A *ᵥ x) j : ℚ) := by
  ext
  simp [mulVec,dotProduct]

set_option maxHeartbeats 450000 in
theorem kernel_lattice (A : Matrix J I ℚ) : ∃ n, Nonempty (KernelLattice A (Fin n)) := by
  let f := (A.mulVecLin.restrictScalars ℤ).comp (Pi.algebraMap I ℤ ℚ)
  obtain ⟨n,i,l,r,zero,back⟩ := kernel_split f
  have kill : A * i.map (algebraMap ℤ ℚ) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h := zero (Pi.single j 1)
    change A *ᵥ (fun k => ((i *ᵥ Pi.single j 1) k : ℚ)) = 0 at h
    rw [← cast_times] at h
    rw [← mulVec_mulVec,zero_mulVec]
    rw [show (fun k : Fin n => (((Pi.single j 1 : Fin n → ℤ) k) : ℚ)) = (Pi.single j 1 : Fin n → ℚ) by
      funext k; simp [Pi.single_apply]] at h
    exact h
  refine ⟨n,⟨⟨i,l,r,le_antisymm ?_ ?_⟩⟩⟩
  · rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,kill,zero_mulVec]
  · intro x hx
    obtain ⟨v,d,hd,hv⟩ := OrbitFrame.clear_row x
    have eq : (fun j => (v j : ℚ)) = d • x := funext hv
    have h : f v = 0 := by
      change A *ᵥ (fun j => (v j : ℚ)) = 0
      rw [eq,mulVec_smul,show A *ᵥ x = 0 from hx,smul_zero]
    apply (Submodule.smul_mem_iff _ hd).mp
    refine ⟨(fun j => ((l *ᵥ v) j : ℚ)),?_⟩
    rw [mulVecLin_apply,cast_times,back v h,eq]

namespace KernelLattice
variable {A : Matrix J I ℚ} (c : KernelLattice A K)
abbrev inc := c.i.map (algebraMap ℤ ℚ)
abbrev proj := c.l.map (algebraMap ℤ ℚ)

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem split : c.proj * c.inc = 1 := by
  rw [proj,inc,← Matrix.map_mul,c.retract,Matrix.map_one] <;> simp

omit [DecidableEq I] [DecidableEq J] in
theorem mapped {E : Type} [Field E] (e : ℚ →+* E) :
    (c.inc.map e).mulVecLin.range = (A.map e).mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · have kill : A * c.inc = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [zero_mulVec,← mulVec_mulVec]
      exact LinearMap.mem_ker.mp (c.range.le ⟨_,rfl⟩)
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
      ← Matrix.map_mul,kill,Matrix.map_zero] <;> simp
  · have q := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← c.range,Module.finrank_pi] at q
    have t := LinearMap.finrank_range_add_finrank_ker (A.map e).mulVecLin
    rw [Module.finrank_pi] at t
    change A.rank + c.inc.rank = _ at q
    change (A.map e).rank + _ = _ at t
    change (c.inc.map e).rank = _
    rw [Matrix.rank_map] at t ⊢
    omega

end KernelLattice
end AbsoluteHodge.Bridge.Disk
