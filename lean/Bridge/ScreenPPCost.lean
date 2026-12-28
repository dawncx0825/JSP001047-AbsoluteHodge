module
public import Bridge.ScreenPPDefect

/-! Recover each arithmetic measurement from two quotient distances at
large fixed integer times. The two disks can use one common integer exponent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena LimitLength

variable [Digit] [Arena.Facts] {ι J : Type} {I : J → Type} {R : ι → J → ℕ → Type}
    {L : Filter ι} {k : ι → ℝ} {T : ℝ} {f : HodgeBounds.Format}
    {d : ∀ i, Diagram I (R i)}
    {A A' : ι → Arena} {song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i)}
    {song' : ∀ i, ℂ → ℝ → BlockStates I (R i) (A' i)}
    {Y : ∀ i, ℂ → A i (d i).Y} {Y' : ∀ i, ℂ → A' i (d i).Y}

def coarse {X Z : Type} [AddCommGroup X] [AddCommGroup Z] (p : Pattern X Z) : Probe X :=
  ⟨p.L,p.B,p.left,p.good_left⟩

def fine {X Z : Type} [AddCommGroup X] [AddCommGroup Z] {p : Pattern X Z}
    (e : Fine p) : Probe X :=
  ⟨e.Q,p.R,e.e,e.chart⟩

def CenterTests (L : Filter ι) (k : ι → ℝ) (d : ∀ i, Diagram I (R i))
    (Y : ∀ i, ℂ → A i (d i).Y) (Y' : ∀ i, ℂ → A' i (d i).Y) : Prop :=
  ∀ p : ∀ i, Probe (d i).Y, ∀ᶠ n : ℕ in atTop, Tendsto
    (fun i => (p i).sought (k i) n (Y i 0) - (p i).sought (k i) n (Y' i 0)) L (𝓝 0)

omit [Arena.Facts] in
lemma CenterTests.close (eq : CenterTests L k d Y Y')
    (hk : ∀ᶠ i in L, 1 < k i) (p : ∀ i, Probe (d i).Y) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L,
    |probe (p i).e (Y i 0) n - probe (p i).e (Y' i 0) n| ≤ δ * √(Real.log (k i)) := by
  filter_upwards [eq p] with n hn
  intro δ hd
  filter_upwards [hk,Metric.tendsto_nhds.mp hn δ hd] with i hi h
  rw [Real.dist_eq, sub_zero, Probe.sought, Probe.sought, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),div_lt_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hi))] at h
  exact h.le

lemma cost_tendsto {h h' : ℝ} (hk : ∀ᶠ i in L, 1 < k i) (hT : 0 ≤ T)
    (fits : ∀ᶠ i in L, (d i).Fits f (k i))
    (disk : SpecDisk L T k (fun i => k i ^ (d i).β) h
      (fun i z θ => (d i).sample T (song i z θ)) Y)
    (disk' : SpecDisk L T k (fun i => k i ^ (d i).β) h'
      (fun i z θ => (d i).sample T (song' i z θ)) Y')
    (still : Quiet L T k d song) (still' : Quiet L T k d song')
    (eq : CenterTests L k d Y Y') :
    Tendsto (fun i => (d i).cost (k i) (Y i 0) - (d i).cost (k i) (Y' i 0)) L (𝓝 0) := by
  let C := LimitLength.Claims.of_prerequisites
  let e i := Classical.choice (C.finer (d i).measure)
  have small := eq.close hk (fun i => coarse (d i).measure)
  have large := eq.close hk (fun i => fine (e i))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨_,⟨δ,hd,apply⟩,h₁,h₂⟩ :=
    ((C.modulus T ((f.N:ℝ)*f.N) (half_pos he)).and (small.and large)).exists
  filter_upwards [hk,fits,center_small hk hT fits disk still hd,
    center_small hk hT fits disk' still' hd,h₁ δ hd,h₂ δ hd] with i hi hf x y hs hl
  have w := (d i).plate.pat.width_le.trans (hf.src.width_le hi.le)
  have hcost := apply (d i).measure (e i) (Real.log_pos hi) w x.1 y.1 x.2 y.2 hl hs
  rw [Real.dist_eq, sub_zero,Diagram.cost,Diagram.cost, ← sub_div, abs_div,
    abs_of_pos (Real.log_pos hi), div_lt_iff₀ (Real.log_pos hi)]
  exact hcost.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (Real.log_pos hi))

def Compared (L : Filter ι) (T : ℝ) (k : ι → ℝ) (d : ∀ i, Diagram I (R i))
    (song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i))
    (song' : ∀ i, ℂ → ℝ → BlockStates I (R i) (A' i)) : Prop :=
  ∀ (h : ℕ), 0 < h → ∀ Y Y',
    SpecDisk L T k (fun i => k i ^ (d i).β) h
      (fun i z θ => (d i).sample T (song i z θ)) Y →
    SpecDisk L T k (fun i => k i ^ (d i).β) h
      (fun i z θ => (d i).sample T (song' i z θ)) Y' →
    CenterTests L k d Y Y'

lemma agrees {s : Shelf I R} {bound : ι → ℕ} (hk : ∀ᶠ i in L, 1 < k i)
    (hT : 0 ≤ T) (fits : ∀ᶠ i in L, ∀ r < bound i, (s.row r i).Fits s.fmt (k i))
    (tests : ∀ d : ∀ i, Diagram I (R i), (∀ᶠ i in L, ∃ n < bound i, d i = s.row n i) →
      Quiet L T k d song ∧ Quiet L T k d song' ∧ Compared L T k d song song') :
    s.Agrees L T k bound song song' := by
  intro d hd h h' hp _ Y Y' spec spec'
  obtain ⟨quiet,quiet',test⟩ := tests d hd
  have fit : ∀ᶠ i in L, (d i).Fits s.fmt (k i) := by
    filter_upwards [fits,hd] with i hi hw
    obtain ⟨n,hn,e⟩ := hw
    rw [e]
    exact hi n hn
  obtain ⟨m,hm⟩ := exists_nat_gt (max h h')
  have pos : 0 < m := by exact_mod_cast hp.trans ((le_max_left h h').trans_lt hm)
  have h₀ := hk.mono fun _ hi => zero_le_one.trans hi.le
  exact cost_tendsto hk hT fit spec spec' quiet quiet'
    (test m pos Y Y' (spec.mono h₀ ((le_max_left ..).trans hm.le))
      (spec'.mono h₀ ((le_max_right ..).trans hm.le)))

end AbsoluteHodge.Bridge.PP
