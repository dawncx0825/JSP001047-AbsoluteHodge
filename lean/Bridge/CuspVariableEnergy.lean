module
public import Bridge.CuspPowerEnergy
public import Bridge.CuspVariableCut

/-! Uniform estimate for variable corrections, using only the
ambient density where the logarithmic cutoff actually moves. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form Kahler Module
open Disk.Shore Disk.Shore.Compact
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3300000
variable {A : Type} [CommRing A] {F : Fiber A}
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)] [CompactSpace (F.total.pt F.s)]
    (M : F.Mask) (P : LogPole (F.X.pt F.s)) (τ : KForm (F.total.pt F.s))
local notation "Q" => F.pole_total P
local notation "Z" => F.X.pt F.s
local notation "X" => F.total.pt F.s

theorem Mask.uniform_error (s k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u R : ℝ}, 0 < u →
      ∀ (L : LogProfile R 1) (h : Form Z), h.HasDeg k →
      (∀ x, (Q).r x ≤ R → BoundedAt τ (F.spread M.θ h) u x) →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : C(Y,X)) (hf : HolImmersion f), PureDim Y s →
      let T := τ.pull f hf
      hodgeEnergy T s (pullGlobal f (fun y => (hf.holAt y).smoothAt)
        (F.spread M.θ (d (P.g L) * h))) ≤
        (finrank ℂ (T.harm 0) : ℂ) * ((K:ℂ) * u) := by
  obtain ⟨D,hD,ho⟩ := boundedAt_uniform τ (Q).Ω
  let A₀ : ℝ := ((2*s : ℕ):ℝ)^k
  let B : ℝ := ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * D) + 1)
  refine ⟨(s.factorial:ℝ)⁻¹ * A₀ * B,by unfold A₀ B;positivity,?_⟩
  intro u R pu L h dh bound Y _ _ _ _ _ f hf hd
  rw [F.spread_dg]
  apply (inner_log_estimate τ (Q) f hf L zero_le_one hd
    (F.spread_deg M.dt dh) pu.le hD.le bound ho).trans_eq
  dsimp only [A₀,B]
  push_cast
  ring

#print axioms Mask.uniform_error
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
