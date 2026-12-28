module
public import Bridge.K1MeshCalls

/-! The single recovery shot is a seed in the same compiler as the probe.
Its phase response therefore has a modulus uniform in the replica count. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating
open scoped Alphabet
variable [Digit] [OriginalSpaceLaws]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {song : Spin → BlockStates ι R c.fuel.A}
    {J T : ℝ} {z : B × Fin N}

open Topology

private lemma under_isometry {Y Z : Type 1} [MetricSpace Y] [MetricSpace Z]
    {f : (ℕ → Spin) → Y} {m : Y → Z}
    (iso : ∀ x y, dist (m x) (m y) = dist x y) {U : Ultrafilter ℕ}
    (h : Fluid U (fun θ => m (f θ))) : Fluid U f := by
  have hm : Isometry m := Isometry.of_dist_eq iso
  exact ⟨hm.isEmbedding.isInducing.continuous_iff.mpr h.continuous, fun hθ => hm.injective (h.agrees hθ)⟩

def varied (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A) (θ : ℕ → Spin) :
    (fest I M).Acts (p.inputsOf ι) :=
  fun n z => ℓ.play c.pod.b σ θ _ (g n z)

def turned (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A) (J T : ℝ) (z : B × Fin N) (n : ℕ) (θ : ℕ → Spin) :=
  TorchScene.moved c.fuel n (duetRack (ι z.1) (p.bin z).r).partition J (J+T)
    (varied ℓ σ g I θ n z)

set_option maxHeartbeats 1300000 in
theorem turn_fluid {n D : ℕ} {P : ∀ X : Reg ℕ, Fleet Bool K X → Prop} {ε ρ : ℝ}
    (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (basic : ∀ z, P _ (g n z)) (rev : Jet.Reverb D ε ρ (signal k n) ℓ σ c.pod P) :
    Fluid c.pod.b.U (turned ℓ σ g I J T z n) := by
  let u := fest I M
  apply under_isometry (m:=run (u.turnGate ι p z n)) (fun x y => dist_run _ x y)
  have eq (θ : ℕ → Spin) : ((counter k M n).render (g n) (lightShot ι p J T z)).eval
      c.pod.C (ℓ.play c.pod.b σ θ) = run (u.turnGate ι p z n) (turned ℓ σ g I J T z n θ) :=
    (ArithmeticPlans.eval_render (u.K n) c.fuel.C
      (ℓ.play c.pod.b σ θ) (g n) (lightShot ι p J T z)).trans
      (u.shot ι p (varied ℓ σ g I θ) z n hJ (add_nonneg hJ hT))
  simp_rw [← eq]
  exact rev.fluid _ (ArithmeticPlans.all_render _ _ basic _)

#print axioms turn_fluid
end AbsoluteHodge.Bridge.K1
