module
public import Bridge.K1Wave
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SeedRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeanCost

/-! Reduce the fee estimate at every sufficiently fine sampling mesh to
a lower bound on the Haar average of the squared diagonal and two
pointwise inequalities. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Presentation Schanuel.Circuit VolumeComparison HodgeBounds.DiagramBounds
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet NNReal ENNReal

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r} {A τ h : ℝ}
    {t : unitInterval}

lemma tip_of_bright {V : Set (Measure Circle)} (g : s.Bright V A τ) (ht : 0 < (t:ℝ)) :
    Tip r.season.L (fun b θ => s.fee b θ t) (t*A) τ := by
  obtain ⟨d,hd,cost⟩ := g.mesh
  refine ⟨d,hd,fun m hm q hq => ?_⟩
  filter_upwards [cost m hm] with b hb
  exact ((hb.2 t ht).nearest q hq).mono (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left (g.amp b.n) ht.le) le_rfl

theorem tip_of_average (hk : 1 < F.k) (ht : 0 < (t:ℝ)) (he : 0 ≤ τ)
    (hh : 0 ≤ h) (tiny : 33 * h ≤ τ^2)
    (amp : ∀ n, s.amp n ≤ A) (hc : ∀ n, Continuous (s.diag n))
    (close : ∃ d > 0, ∀ n θ θ', dist θ' θ ≤ d →
      |s.diag n θ ^ 2 - s.diag n θ' ^ 2| ≤ h)
    (point : ∀ θ, ∀ᶠ b in r.season.L,
      -h ≤ gap (s.amp b.n) (s.diag b.n) θ ∧ s.Scored h b θ)
    (mean : ∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
      (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h) :
    Tip r.season.L (fun b θ => s.fee b θ t) (t*A) τ := by
  obtain ⟨d,hd,uniform⟩ := close
  refine ⟨d,hd,fun m hm q hq => ?_⟩
  rw [← r.season.large,eventually_map] at mean
  filter_upwards [mean,(eventually_all_finset m).mpr fun z _ => point z] with b hb score
  have hp : ∀ ν ∈ ({circleMeasure} : Set (Measure Circle)), IsProbabilityMeasure ν := by
    rintro ν rfl
    infer_instance
  have cover : ∃ ν ∈ ({circleMeasure} : Set (Measure Circle)),
      circleMeasure ≤ ((1:ℝ≥0):ℝ≥0∞) • ν := ⟨_,rfl,by simp⟩
  have measured := settle hp cover (hc b.n) hh hm (uniform b.n)
    (fun θ hθ => (score θ hθ).1) (by rintro ν rfl; exact hb)
  have upper : h ≤ (6 + 5 * ((1:ℝ≥0):ℝ)) * h := by norm_num;linarith
  have total := measured.gratuity (hh.trans upper) (mul_nonneg ht.le (s.amp_nonneg hk _))
    (fee := fun θ => s.fee b θ t) (fun _ => div_nonneg dist_nonneg (uMac_pos hk _).le)
    (fun θ hθ => ?_) he (by norm_num;linarith)
  · exact (total.nearest q hq).mono (fun _ => le_rfl)
      (mul_le_mul_of_nonneg_left (amp _) ht.le) le_rfl
  · apply ((score θ hθ).2.recover t ht).trans
    refine add_le_add (add_le_add le_rfl ?_) upper
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr t.2.2)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.le))


section
open Seating
variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ) {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A)
    (song : Spin → BlockStates ι R c.fuel.A)
    (J T : ℝ) (z : B × Fin N)

@[implicit_reducible] def slotStudy : Study I where
  X := p.M ι z
  L := _
  H := _
  partition := (duetRack (ι z.1) (p.bin z).r).partition
  J := J
  J' := J + T
  mode := (fest I M).modeSafe
  action n θ := act ℓ σ g I θ n z
  seed θ := thaw I.G J (p.light ι z (song θ))

theorem slotStudy_fee (b : Study.Cast I) (θ : Torus) (t : unitInterval) :
    (slotStudy ℓ σ g I song J T z).fee b θ t = slotFee ℓ σ g I song J T t z b θ := rfl

end
end AbsoluteHodge.Bridge.K1
