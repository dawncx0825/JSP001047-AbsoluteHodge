module
public import Bridge.ScreenPPFramed
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DefectBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.QuotientDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LengthEstimates

/-! Control the self-defect at the disk center by the error in the samples.
Only turn zero is needed for the boundary estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena MeasureTheory

variable [Digit] [Arena.Facts] {A : Arena} {X : Type} [AddCommGroup X]

lemma d_lip (x y : A X) :
    Arena.D x x ≤ Arena.D y y + 3 * √(width X) * dist x y := by
  have d : dist (lowOut x x) (lowOut y y) ≤ dist x y + dist x y := by
    refine (dist_gradeQ _ _ _).trans ((dist_triangle _ (x ⊠ y) _).trans ?_)
    rw [dist_pack_left, dist_pack_right]
  have lip (x y : A X) : A.length x - A.length y ≤ √(width X) * dist x y := by
    have h := (A.lipschitz_length X).dist_le_mul x y
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have v := (lip (lowOut y y) (lowOut x x)).trans (mul_le_mul_of_nonneg_left
    ((dist_comm _ _).le.trans d) (Real.sqrt_nonneg _))
  rw [length_lowOut, length_lowOut] at v
  linarith [lip x y]

lemma d_center {Y : ℂ → A X} {S b : ℝ} (hs : 0 ≤ S) (h : WHolo Y (specDom S))
    (hb : ∀ z : ℂ, ‖z‖ = Real.exp (-S) → Arena.D (Y z) (Y z) ≤ b) :
    Arena.D (Y 0) (Y 0) ≤ b := by
  let φ := fun z : ℂ => (Real.exp (-S) : ℂ) * z
  have norm (z : ℂ) : ‖φ z‖ = Real.exp (-S) * ‖z‖ := by
    simp only [φ,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have maps : Set.MapsTo φ (Metric.closedBall 0 1) (specDom S) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [specDom, Metric.mem_closedBall, dist_zero_right, norm]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hz).trans ?_
    rw [Real.exp_le_exp]
    linarith
  have circle (z : Circle) : ‖φ z‖ = Real.exp (-S) := by rw [norm, Circle.norm_coe, mul_one]
  let u : C(Circle,A X) := ⟨fun z => Y (φ z),
    h.continuousOn.comp_continuous (show Continuous (fun z : Circle => φ z) by unfold φ; fun_prop)
      (fun z => specDom_circle hs (circle z))⟩
  have hc := h.center φ ⟨by unfold φ; fun_prop,by unfold φ; fun_prop⟩ maps u (fun _ => rfl)
  rw [show φ 0 = 0 by simp [φ]] at hc
  rw [← hc]
  refine (defect_wCenter id u u).trans ?_
  have hi := loop_integrable ((continuous_defect id).comp (u.continuous.prodMk u.continuous))
  refine (integral_mono hi (integrable_const b) (fun z => hb _ (circle z))).trans ?_
  simp

section
variable {J : Type} {I : J → Type} {R : J → ℕ → Type} {k T h δ : ℝ} {f : HodgeBounds.Format}
    {d : Diagram I R} {song : ℂ → ℝ → BlockStates I R A} {Y : ℂ → A d.Y}

lemma center_bound (hk : 1 ≤ k) (hT : 0 ≤ T) (hd : d.Fits f k) (pos : 0 ≤ δ)
    (disk : SpecAt T k (k ^ d.β) h δ (fun z θ => d.sample T (song z θ)) Y)
    (still : ∀ z, ‖z‖ = Real.exp (-(k ^ d.β)) → (song z 0).Still T (δ * Real.log k)) :
    Arena.D (Y 0) (Y 0) ≤ 4 * f.N * δ * Real.log k := by
  have log := Real.log_nonneg hk
  apply d_center (Real.rpow_nonneg (zero_le_one.trans hk) _) disk.holo
  intro z hz
  let x := d.sample T (song z 0)
  have small : Arena.D x x ≤ f.N * (δ * Real.log k) :=
    ((still _ hz).sample hT (mul_nonneg pos log) d.plate).self_id.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.src.card) (mul_nonneg pos log))
  have hw : √(width d.Y) ≤ f.N * √(Real.log k) := by
    have w := Real.sqrt_le_sqrt (d.plate.pat.width_le.trans (hd.src.width_le hk))
    rwa [← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at w
  have close : dist (Y z) x ≤ δ * √(Real.log k) := disk.circle z hz 0 (Set.mem_univ _)
  refine (d_lip (Y z) x).trans ((add_le_add small (mul_le_mul
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 3)) close dist_nonneg (by positivity))).trans ?_)
  rw [show 3 * ((f.N:ℝ) * √(Real.log k)) * (δ * √(Real.log k)) =
    3 * f.N * δ * (√(Real.log k))^2 by ring, Real.sq_sqrt log]
  exact le_of_eq (by ring)
end

variable {ι J : Type} {I : J → Type} {R : ι → J → ℕ → Type} {L : Filter ι}
    {k : ι → ℝ} {T : ℝ} {f : HodgeBounds.Format} {d : ∀ i, Diagram I (R i)}
    {A : ι → Arena} {song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i)}
    {Y : ∀ i, ℂ → A i (d i).Y}

omit [Arena.Facts] in
def Quiet (L : Filter ι) (T : ℝ) (k : ι → ℝ) (d : ∀ i, Diagram I (R i))
    (song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, ∀ z, ‖z‖ = Real.exp (-(k i ^ (d i).β)) →
    (song i z 0).Still T (δ * Real.log (k i))

lemma center_small {h : ℝ} (hk : ∀ᶠ i in L, 1 < k i) (hT : 0 ≤ T)
    (fits : ∀ᶠ i in L, (d i).Fits f (k i))
    (disk : SpecDisk L T k (fun i => k i ^ (d i).β) h
      (fun i z θ => (d i).sample T (song i z θ)) Y)
    (still : Quiet L T k d song) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, Caps 0 T (Y i 0) ∧ Arena.D (Y i 0) (Y i 0) ≤ ε * Real.log (k i) := by
  let δ := ε / (4 * f.N + 1)
  have hp : 0 < δ := by unfold δ; positivity
  have ha : 4 * f.N * δ ≤ ε := by
    unfold δ; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hk,fits,disk δ hp,still δ hp] with i hi hd hy hs
  exact ⟨hy.caps _ (specDom_zero _), (center_bound hi.le hT hd hp.le hy hs).trans
    (mul_le_mul_of_nonneg_right ha (Real.log_nonneg hi.le))⟩

end AbsoluteHodge.Bridge.PP
