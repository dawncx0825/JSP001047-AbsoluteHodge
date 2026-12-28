module
public import Bridge.ScreenPPReguard

/-! Monodromy generation and the full marked block are preserved by an integral change of basis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OrbitFrame
variable {n : Type} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {W : Hall} {C : Cage W} {V : HodgeSystem p C.W n}
    {T : C.TangentialMarking} {U : HodgeSystem p W n}

local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)

lemma reframe_generates (D : GL n ℤ) (h : C.Generates V) :
    C.Generates (reframe V (gl D)) := by
  intro x
  let A := gl D
  let L := A.inv.mulVecLin
  have hs : Function.Surjective L := mulVec_surjective_iff_isUnit.mpr (A⁻¹).isUnit
  have span := congrArg (Submodule.map L) (h x)
  unfold Cage.GeneratesByMonodromy at *
  rw [Submodule.map_span, Submodule.map_top,LinearMap.range_eq_top.mpr hs] at span
  apply top_unique
  apply span.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨_,⟨v,hv,g,⟨γ,e,rfl⟩,rfl⟩,rfl⟩
  let G := V.betti (C.gate.lift x) (C.gate.lift x) (.mk γ)
  refine ⟨D.inv *ᵥ v,reframe_guard D hv,A⁻¹ * G * A,⟨γ,e,rfl⟩,?_⟩
  have u : A.val *ᵥ (fun i => ((D.inv *ᵥ v) i : ℚ)) = fun i => (v i : ℚ) := by
    have q := guard_vector D v ℚ
    simpa [A] using q
  change (A.inv * G.val * A.val) *ᵥ _ = A.inv *ᵥ (G.val *ᵥ _)
  rw [← mulVec_mulVec,u,← mulVec_mulVec]

theorem reframe_block (D : GL n ℤ) (h : T.Block V U) :
    T.Block (reframe V (gl D)) (reframe U (gl D)) :=
  ⟨h.aux,h.large,reframe_tuning D h.tuning,reframe_generates D h.generates⟩

end AbsoluteHodge.Bridge.Disk
