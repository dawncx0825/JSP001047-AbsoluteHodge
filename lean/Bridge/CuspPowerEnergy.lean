module
public import Bridge.CuspLogEstimate
public import Bridge.CuspPowerUniform
import Mathlib.Tactic.Ring

/-! Localize the energy estimate to the transition set of the
cutoff. The defect has a power bound wherever this set lies. -/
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

open Filter Topology in
theorem LogPole.d_outer (L : LogProfile R ε) {y : X} (h : R < P.r y) :
    (d (P.g L)).ZeroAt y := by
  have he : ∀ᶠ z in 𝓝 y, (P.g L).EqAt (1 : Form X) z :=
    (P.continuous.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hz => P.g_outer L hz.le
  simpa only [d_one] using eqAt_d he trivial trivial

theorem inner_log_estimate (L : LogProfile R ε) (he : 0 ≤ ε)
    (hd : PureDim Y s) (da : α.HasDeg k)
    (hc : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ∀ x, P.r x ≤ R → BoundedAt τ α C x) (ho : ∀ x, BoundedAt τ P.Ω D x) :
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
    (fun y h => ha _ (le_of_not_gt fun l => h (Q.d_outer L l))) H
  have dv : ((p₀) α).HasDeg k := da.pull (f := f)
    (fun y _ => (hf.holAt y).smoothAt) (fun _ _ => trivial)
  have de : (p₀) (d (P.g L)) = d (Q.g L) :=
    (show (p₀) (d (P.g L)) = d ((p₀) (P.g L)) from (d_pull _).symm).trans
      (congrArg d (cutoff_pull P f hf L))
  rw [map_mul,de]
  exact energy_bound (ρ) s ((Q.g_degree L).d.mul dv) q

theorem power_energy (s : ℕ) (da : α.HasDeg k) (hp : HasEquation P.r)
    (hv : ∀ y, P.r y = 0 → α.ZeroAt y) :
    ∃ (N : ℕ) (δ K : ℝ), 0 < N ∧ 0 < δ ∧ 0 ≤ K ∧ ∀ {u ε : ℝ},
      0 < u → u ≤ δ → ∀ L : LogProfile (u^N) ε, 0 ≤ ε →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → X) (hf : HolImmersion f), PureDim Y s →
      let T := τ.pull f hf
      hodgeEnergy T s (pullGlobal f (fun y => (hf.holAt y).smoothAt) (d (P.g L) * α)) ≤
        (finrank ℂ (T.harm 0) : ℂ) * ((K:ℂ) * ε * u) := by
  obtain ⟨N,δ,pδ,pN,ha⟩ := density_power τ α P hp hv
  obtain ⟨D,hD,ho⟩ := boundedAt_uniform τ P.Ω
  let A : ℝ := ((2*s : ℕ):ℝ)^k
  let B : ℝ := ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * D) + 1)
  refine ⟨N,δ,(s.factorial:ℝ)⁻¹ * A * B,pN,pδ,by unfold A B;positivity,?_⟩
  intro u ε pu hu L he Y _ _ _ _ _ f hf hd
  apply (inner_log_estimate τ P f hf L he hd da pu.le hD.le (ha u pu hu) ho).trans_eq
  dsimp only [A,B]
  push_cast
  ring

#print axioms power_energy
end AbsoluteHodge.Bridge.Disk.Shore
