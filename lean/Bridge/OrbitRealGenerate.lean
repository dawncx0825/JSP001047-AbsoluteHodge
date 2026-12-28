module
public import Bridge.OrbitRealTravel
public import Bridge.OrbitRealSource

/-! Monodromy generation can be checked in one geometric fiber. In
particular one nonzero guarded vector suffices in the irreducible case. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem p C.W ι}

theorem generates_gate (h : C.GeneratesByMonodromy V.toArithmeticSystem C.W.zero
    {v | (V.pull C.gate).Guards v}) : C.Generates V := by
  intro x
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨u,hu,g,hg,rfl⟩
  exact ⟨u,hu,g,(orbit_along_gate C _ _ W.zero x).mp (by rwa [C.gate_zero]),rfl⟩

def IrredAtHome (C : Cage W) (A : ArithmeticSystem p C.W ι) : Prop :=
  ∀ L : Submodule ℚ (ι → ℚ), (∀ g, C.Orbit A C.W.zero g → ∀ v ∈ L, g.val *ᵥ v ∈ L) →
    L ≠ ⊥ → L = ⊤

theorem generates_of_irred {v : ι → ℤ} (hi : IrredAtHome C V.toArithmeticSystem)
    (hv : (V.pull C.gate).Guards v) (hn : v ≠ 0) : C.Generates V := by
  apply generates_gate
  let L : Submodule ℚ (ι → ℚ) := Submodule.span ℚ {w | ∃ u : ι → ℤ,
    (V.pull C.gate).Guards u ∧ ∃ g, C.Orbit V.toArithmeticSystem C.W.zero g ∧
      g.val *ᵥ (fun i => (u i : ℚ)) = w}
  apply hi L
  · intro g hg
    suffices e : L ≤ L.comap g.val.mulVecLin from fun _ hw => e hw
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,a,ha,rfl⟩
    apply Submodule.subset_span
    refine ⟨u,hu,g*a,hg.mul ha,?_⟩
    rw [Units.val_mul,← mulVec_mulVec]
    rfl
  · intro h
    have hmem : (fun i => (v i : ℚ)) ∈ L := Submodule.subset_span
      ⟨v,hv,1,Cage.orbit_one,by rw [Units.val_one,one_mulVec]⟩
    rw [h,Submodule.mem_bot] at hmem
    apply hn
    funext i
    apply Int.cast_injective (α := ℚ)
    simpa using congrFun hmem i

theorem guards_of_anchor {U : HodgeSystem p W ι} {v : ι → ℤ}
    (ha : ∀ a, (U.onAnchor a).val *ᵥ (fun i => (v i : ℚ_[p])) = fun i => (v i : ℚ_[p]))
    (hh : ∀ x, (U.fiber x).IsHodge (fun i => (v i : ℂ))) : U.Guards v where
  invariant s t r := by
    have h := ha (W.moor s t r)
    rwa [ArithmeticSystem.onAnchor_moor] at h
  hodge := hh

open DigitWindows

def LineSource.of_irred [Digit] {V : HodgeSystem Digit.val C.W ι} (h : V.IntegralVariation 0)
    {v : ι → ℤ} (hi : IrredAtHome C V.toArithmeticSystem) (hv : (V.pull C.gate).Guards v)
    (hn : v ≠ 0) (hc : C.cusp) (hl : C.large) : LineSource W :=
  ⟨C,ι,V,h,generates_of_irred hi hv hn,hc,hl⟩

end AbsoluteHodge.Bridge.Disk
