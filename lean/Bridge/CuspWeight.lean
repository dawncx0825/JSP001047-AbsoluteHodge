module
public import Bridge.OrbitRealShoreSeed
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskGaugeLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-! For the invariant image, the negative steps alone require
lifts through powers of the logarithm of inertia. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems SchwarzBounds
open IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Topology Matrix.Norms.Operator
set_option maxHeartbeats 1100000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : MHS I} {L : MHS J} {T : Mat J} {f : ℂ → Filtration J}
    {B : Matrix J I ℂ}

/-- Describe every step of the monodromy weight filtration on fixed vectors. -/
theorem invariant_step (lim : SchwarzBounds.Limit 0 T f L) (fixed : T * B = B)
    (v : I → ℂ) (a : ℤ) :
    B *ᵥ v ∈ L.W a ↔
      (a < 0 → ∃ y, (logarithm T)^(-a).toNat *ᵥ y = B *ᵥ v) := by
  let N := logarithm T
  have q : IsQuasiUnipotent T := ⟨1,one_pos,by simpa using lim.unip⟩
  have kill : N *ᵥ B *ᵥ v = 0 := by
    rw [mulVec_mulVec,show N = logarithm T from rfl,
      ← logarithm_intertwine (f := B) one_quasi q (by simp [fixed]),
      logarithm_one,Matrix.mul_zero,zero_mulVec]
  rw [lim.weight,sub_zero]
  let d := (-a).toNat
  constructor
  · intro h _
    have le : mw N a ≤ LinearMap.range (N^d).toLin' := by
      apply mw_le.mpr
      intro j k hj x _
      have dj : d ≤ j := by unfold d; omega
      refine ⟨(N^(j-d)) *ᵥ x,?_⟩
      change N^d *ᵥ N^(j-d) *ᵥ x = _
      rw [mulVec_mulVec,← pow_add,Nat.add_sub_of_le dj]
    exact le h
  · intro get
    obtain ⟨y,hy⟩ : ∃ y, N^d *ᵥ y = B *ᵥ v := by
      by_cases ha : a < 0
      · exact get ha
      · exact ⟨B *ᵥ v,by simp [d,Int.toNat_eq_zero.mpr (by omega : -a ≤ 0)]⟩
    rw [← hy]
    exact mem_mw (N:=N) (j:=d) (k:=0) (by unfold d;omega) (by rw [hy];simpa using kill)

#print axioms invariant_step
end AbsoluteHodge.Bridge.Disk.Shore
