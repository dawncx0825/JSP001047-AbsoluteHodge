module
public import Bridge.CuspLogCut
public import Bridge.CuspEnergyWedge
public import Bridge.CuspEnergyStokes
import Mathlib.Tactic.Ring

/-! The energy bound is uniform over all compact smooth immersed
fibers. Constants depend only on the fixed ambient forms and dimensions,
not on the immersion, the outer radius or the cutoff profile. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Module
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3000000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y] [MetrizableSpace Y]
    (τ : KForm X) (P : LogPole X) {α : Form X} {R ε C D : ℝ} {k s : ℕ}
    (f : Y → X) (hf : HolImmersion f)
local notation "ρ" => τ.pull f hf
local notation "p₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem cutoff_pull (L : LogProfile R ε) :
    (p₀) (P.g L) = (P.pull f hf.holAt).g L := by
  unfold LogPole.g logScalar
  erw [pull_ofFun]
  rfl

theorem log_estimate (L : LogProfile R ε) (he : 0 ≤ ε)
    (hd : PureDim Y s) (da : α.HasDeg k)
    (hc : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ∀ x, BoundedAt τ α C x) (ho : ∀ x, BoundedAt τ P.Ω D x) :
    let A : ℂ := ((2*s : ℕ):ℂ)^k * (C:ℂ)
    let B : ℝ := ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * D) + 1)
    hodgeEnergy (ρ) s ((p₀) (d (P.g L) * α)) ≤
      (finrank ℂ ((ρ).harm 0) : ℂ) * ((s.factorial:ℂ)⁻¹ * (A * (ε * (B:ℂ)))) := by
  let Q := P.pull f hf.holAt
  let B : ℝ := ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * D) + 1)
  have hh (y) (h : (Q.g L).value y ≠ 0) : ‖((ρ).δ (Q.v L)).value y‖ ≤ B :=
    trace_bound τ f hf hd P.deg ho (Q.v_degree L) (Q.curvature_at L h)
  have pb : 0 ≤ B := by unfold B; positivity
  have H : Dominated (ρ) (d (Q.g L)) ((ε:ℂ)*B) ((ε:ℂ) • (Q.g L * (ρ).S (Q.v L))) :=
    cutoff_dominated (ρ) pb he (Q.g_degree L) (Q.v_degree L)
    (Q.g_real L) (Q.v_real L) (Q.g_range L) (Q.slope L) hh
  have q : Dominated (ρ) (d (Q.g L) * (p₀) α)
      ((((2*s : ℕ):ℂ)^k * (C:ℂ)) * (ε * (B:ℂ)))
      ((((2*s : ℕ):ℂ)^k * (C:ℂ)) • ((ε:ℂ) • (Q.g L * (ρ).S (Q.v L)))) :=
    dominated_wedge f hf hd da (Q.g_degree L) (Q.g_real L) hc
    (fun _ _ => ha _) H
  have dv : ((p₀) α).HasDeg k := da.pull (f := f)
    (fun y _ => (hf.holAt y).smoothAt) (fun _ _ => trivial)
  have de : (p₀) (d (P.g L)) = d (Q.g L) :=
    (show (p₀) (d (P.g L)) = d ((p₀) (P.g L)) from (d_pull _).symm).trans
      (congrArg d (cutoff_pull P f hf L))
  rw [map_mul,de]
  exact energy_bound (ρ) s ((Q.g_degree L).d.mul dv) q

theorem uniform_log_estimate (s : ℕ) (da : α.HasDeg k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R ε : ℝ}, ∀ L : LogProfile R ε, 0 ≤ ε →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → X) (hf : HolImmersion f), PureDim Y s →
      let T := τ.pull f hf
      hodgeEnergy T s (pullGlobal f (fun y => (hf.holAt y).smoothAt) (d (P.g L) * α)) ≤
        (finrank ℂ (T.harm 0) : ℂ) * ((K:ℂ) * ε) := by
  obtain ⟨C,hc,ha⟩ := boundedAt_uniform τ α
  obtain ⟨D,hD,ho⟩ := boundedAt_uniform τ P.Ω
  let A : ℝ := ((2*s : ℕ):ℝ)^k * C
  let B : ℝ := ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * D) + 1)
  refine ⟨(s.factorial:ℝ)⁻¹ * A * B,by unfold A B;positivity,?_⟩
  intro R ε L he Y _ _ _ _ _ f hf hd
  apply (log_estimate τ P f hf L he hd da hc.le hD.le ha ho).trans_eq
  dsimp only [A,B]
  push_cast
  ring

#print axioms log_estimate
#print axioms uniform_log_estimate
end AbsoluteHodge.Bridge.Disk.Shore
