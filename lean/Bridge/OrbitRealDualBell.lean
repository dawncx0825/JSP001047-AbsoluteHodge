module
public import Bridge.OrbitRealContravariant

/-! Dual generation on the same punctured-line family. The integral
multiples may depend on the generating vector. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OrbitFrame
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems PeriodBounds.HodgeBounds

variable {W : Hall} {I : Type} [DecidableEq I] [Fintype I] {p : ℕ} [Fact p.Prime]
    {C : Cage W} {V : HodgeSystem p C.W I}

theorem displays_dual (h : V.IntegralVariation 0) (g : C.Displays V) : C.Displays V.dual := by
  obtain ⟨B,hB⟩ := h.polar
  obtain ⟨A,hA,hU⟩ := rational_polarization hB
  intro t
  let x := C.gate.lift t
  let L : Submodule ℚ (I → ℚ) := Submodule.span ℚ {w | ∃ v : I → ℤ,
    (V.dual.pull C.gate).Keeps v ∧ ∃ a, C.Orbit V.dual.toArithmeticSystem x a ∧
      a.val *ᵥ (fun i => (v i : ℚ)) = w}
  change L = ⊤
  suffices hl : ⊤ ≤ L.comap A.mulVecLin by
    refine eq_top_iff.mpr ?_
    intro v _
    obtain ⟨u,rfl⟩ := mulVec_surjective_iff_isUnit.mpr hU v
    exact hl (Submodule.mem_top (x := u))
  rw [← g t]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,a,ha,rfl⟩
  obtain ⟨y,e,γ,rfl,hp⟩ := Cage.orbit_iff_mark.mp ha
  obtain ⟨v',d,hd⟩ := clear_row (A *ᵥ (fun i => (v i : ℚ)))
  have eq : (fun i => (v' i : ℚ)) = d • A.mulVec (fun i => (v i : ℚ)) := funext hd.2
  change A *ᵥ ((V.shift y x e).val *ᵥ (fun i => (v i : ℚ))) ∈ L
  rw [mulVec_mulVec,← rational_shift hB hA,← mulVec_mulVec]
  apply (Submodule.smul_mem_iff L hd.1).mp
  apply Submodule.subset_span
  refine ⟨v',dual_keeps (hB.pull C.gate) hA hv hd,V.dual.shift y x e,
    Cage.orbit_iff_mark.mpr ⟨y,e,γ,rfl,hp⟩,?_⟩
  rw [eq,mulVec_smul]

def markedOfVariation (h : V.IntegralVariation 0) (g : C.Generates V) :
    MarkedBlock (markedLines C) I :=
  blockOf C h.bettiIntegral g (displays_dual h g.displays)

end AbsoluteHodge.Bridge.Disk
