module
public import Bridge.OrbitRealCycle
/-! A nonzero test killing the ambient part descends through its quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Projection
variable {H : Hall} {C : Cage H} {p : ℕ} [Fact p.Prime]
    {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] {q : ℤ}
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J} {T : HodgeSystem p H L}

theorem generates_difference [Unique L] (u : (R.tensor (HodgeSystem.tate p C.W q)).Map V)
    (hu : u.Epi) (h : V.IntegralVariation 0) (hi : IrredAtHome C V.toArithmeticSystem)
    (a b : (R.pull C.gate).Map T)
    (kills : ∀ v, u.β *ᵥ v = 0 → a.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v) =
        b.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v))
    (hit : ∃ v, a.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v) ≠
        b.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v)) :
    C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  let f := HodgeSystem.Map.id (R.tensor (HodgeSystem.tate p C.W q))
  let d := twisted_test f (a + -b)
  have eq (v) : d.β *ᵥ v = 0 ↔ a.β *ᵥ (narrow f *ᵥ v) = b.β *ᵥ (narrow f *ᵥ v) := by
    have z (j : L) : (d.β *ᵥ v) (j,()) = ((a.β *ᵥ (narrow f *ᵥ v)) - (b.β *ᵥ (narrow f *ᵥ v))) j := by
      rw [twisted_test_apply,HodgeSystem.Map.add_β,HodgeSystem.Map.neg_β,add_mulVec,neg_mulVec,
        sub_eq_add_neg]
    rw [← sub_eq_zero (a := a.β *ᵥ (narrow f *ᵥ v))]
    constructor
    · intro hv; funext j; rw [← z,hv]; rfl
    · intro hv; funext ⟨j,⟨⟩⟩; rw [z,hv]; rfl
  have sub : u.β.mulVecLin.ker ≤ d.β.mulVecLin.ker := fun v hv => (eq v).mpr (kills v hv)
  obtain ⟨A,e⟩ := mat_ker_desc hu sub
  obtain ⟨g,rfl⟩ := (u.pull C.gate).desc_epi hu d A e
  have ng : g.β ≠ 0 := by
    obtain ⟨v,hv⟩ := hit
    intro zero
    apply hv
    apply (eq v).mp
    rw [← e,zero,Matrix.zero_mul,zero_mulVec]
  let : Unique (L × Unit) := ⟨⟨(default,())⟩,fun _ => Subsingleton.elim ..⟩
  simpa only [HodgeSystem.tate,HodgeSystem.pull_powers] using generates_endpoint h hi g ng

end AbsoluteHodge.Bridge.Disk
