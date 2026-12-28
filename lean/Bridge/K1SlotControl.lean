module
public import Bridge.K1Shot

/-! A common modulus for the unsquared diagonal suffices. A single net
bounds the tail using eventual pointwise control. Compactness handles the
finite prefix of replica counts. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] {r : F.SynchronizedShift F.A}
    {s : Study r} {A h : ℝ}

theorem sector_of_modulus (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J')
    (pos : 0 < h) (amp : ∀ n, s.amp n ≤ A)
    (modulus : ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n θ θ', dist θ θ' ≤ ρ →
      |s.diag n θ - s.diag n θ'| ≤ ε)
    (steady : ∀ θ, ∀ᶠ b in r.season.L, s.Steady (tolerance A h) b θ)
    (mean : ∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
      (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h) :
    SectorTest s A h := by
  have cont (n) : Continuous (s.diag n) := by
    apply Metric.continuous_iff.mpr
    intro θ ε he
    obtain ⟨ρ,hρ,close⟩ := modulus (ε/2) (by positivity)
    exact ⟨ρ,hρ,fun θ' hn => by rw [Real.dist_eq]; exact (close _ _ _ hn.le).trans_lt (by linarith)⟩
  refine sector_of_steady hk hJ hJ' pos amp cont ?_ steady mean
  obtain ⟨d,hd,close⟩ := modulus 1 one_pos
  obtain ⟨net,cover⟩ := exists_net (X := Torus) hd
  have tailBound : ∀ᶠ n in atTop, ∀ θ ∈ net, |s.diag n θ| ≤ √(2*A^2+h) := by
    rw [← r.season.large,eventually_map]
    filter_upwards [(eventually_all_finset net).mpr fun θ _ => steady θ] with b safe
    intro θ hθ
    have paid := (score_of_steady hk hJ hJ' pos.le
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _))
      (tolerance_pay pos) (amp _) (safe θ hθ)).1
    unfold gap at paid
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [paid,pow_le_pow_left₀ (s.amp_nonneg hk b.n) (amp _) 2]
  obtain ⟨N,hn⟩ := eventually_atTop.1 tailBound
  have earlier : Continuous (fun x : Fin N × Torus => |s.diag x.1.val x.2|) := by
    apply continuous_prod_of_discrete_left.mpr
    exact fun i => (cont i.val).abs
  obtain ⟨L,hL⟩ := (isCompact_range earlier).bddAbove
  let R := max L (√(2*A^2+h)) + 1
  have nonneg : 0 < R := add_pos_of_nonneg_of_pos
    ((Real.sqrt_nonneg _).trans (le_max_right ..)) one_pos
  have bound (n) (θ) : |s.diag n θ| ≤ R := by
    by_cases hn' : n < N
    · exact (hL (Set.mem_range_self (f := fun x : Fin N × Torus => |s.diag x.1.val x.2|)
        (⟨n,hn'⟩,θ))).trans ((le_max_left ..).trans (le_add_of_nonneg_right zero_le_one))
    · obtain ⟨u,hu,near⟩ := cover θ
      have eq := close n u θ near
      have b := (hn n (le_of_not_gt hn') u hu).trans (le_max_right L _)
      unfold R
      exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp eq).2],
        by linarith [(abs_le.mp b).2,(abs_le.mp eq).1]⟩
  obtain ⟨δ,hδ,near⟩ := modulus (h/(2*R)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro n θ θ' hn'
  rw [sq_sub_sq,abs_mul]
  have pairBound : |s.diag n θ + s.diag n θ'| ≤ 2*R :=
    (abs_add_le ..).trans (by linarith [bound n θ,bound n θ'])
  exact (mul_le_mul_of_nonneg_right pairBound (abs_nonneg _)).trans
    ((le_div_iff₀' (by positivity : 0 < 2*R)).mp (near n θ θ' ((dist_comm ..).le.trans hn')))

end AbsoluteHodge.Bridge.K1
