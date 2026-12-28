module
public import Bridge.CuspMetricFamily

/-! The metric constants are uniform over all smooth immersed fibres
of the given dimension. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Betti Module
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3200000
variable {I : Type*} [Fintype I] {X Y : Type}
    [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]
    (τ : KForm X) (P : I → LogPole X) {D : I → ℝ} (f : Y → X) (hf : HolImmersion f)
local notation "ρ" => τ.pull f hf
local notation "p₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem curv_pull {s : ℕ} (hd : PureDim Y s)
    (hD : ∀ i, 0 ≤ D i) (ho : ∀ i x, BoundedAt τ (P i).Ω (D i) x) :
    CurvControl (ρ) (fun i => (P i).pull f hf.holAt)
      (fun i => ((2*s:ℕ):ℝ)^2 * D i + 1) := by
  intro i n e y hy w
  have hn := pure_n hd e hy
  subst n
  obtain ⟨b,hb⟩ := exists_paired (Cn s)
  have dΩ : (P i).Ω.HasDeg (2:ℕ) := (P i).deg
  have u := density_in_chart f hf e b hb hy dΩ (ho i _)
  have d' : ((p₀) (P i).Ω).HasDeg 2 := ((P i).deg).pull (f := f)
    (fun y _ => (hf.holAt y).smoothAt) (fun _ _ => trivial)
  exact curvature_bound ((ρ).positive e hy) hb (d'.eval e.symm y)
    (C := ((2*s:ℕ):ℝ)^2 * D i) (by rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast];exact u)
    (mul_nonneg (sq_nonneg _) (hD i)) w

theorem metric_uniform [DrCmp] (s : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {R ε : ℝ}, ∀ L : LogProfile R ε, 0 ≤ ε →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → X) (hf : HolImmersion f), PureDim Y s →
      ∃ S : KForm Y, S.betti = (τ.pull f hf).betti ∧ Stronger S ((halfK τ).pull f hf) ∧
        SlopeControl S (fun i => ((P i).pull f hf.holAt).g L) (ε*M) := by
  choose D hD ho using fun i => boundedAt_uniform τ (P i).Ω
  let T := fun i => ((2*s:ℕ):ℝ)^2 * D i + 1
  have ht : ∀ i, 0 ≤ T i := fun i => add_nonneg
    (mul_nonneg (sq_nonneg _) (hD i).le) zero_le_one
  refine ⟨allowance T,allowance_pos ht,?_⟩
  intro R ε L he Y _ _ _ _ _ f hf hd
  obtain ⟨S,hb,hs,hc⟩ := metric_family L he ht
    (curv_pull τ P f hf hd (fun i => (hD i).le) ho)
  refine ⟨S,hb,?_,hc⟩
  intro n e y hy v
  have eq : ((halfK τ).pull f hf).form = (halfK (τ.pull f hf)).form := by
    change pullGlobal f (fun x => (hf.holAt x).smoothAt) (((((2:ℝ)⁻¹ : ℝ):ℂ)) • τ.form) = _
    rw [map_smul]
    rfl
  rw [eq]
  exact hs e hy v

#print axioms metric_uniform
end AbsoluteHodge.Bridge.Disk.Shore
