module
public import Bridge.K1DipoleRoof

/-! Shrinking both discs by a fixed factor leaves room for a full collar.
An explicit logarithmic barrier gives a positive inward flux on every
lift of the first disc. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Dipole
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open SurfaceMetric SurfaceEnergy Set Filter Topology Metric TopologicalSpace MeasureTheory
open OAI.Analysis.Harmonic

def poles {ι : Type} (s t : ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun _ => s) (fun _ => t)

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
  {r : Roof p} {x y : r.T} {l : ℝ}

lemma flip (r : Roof p) (x y : r.T) (w : r.cap.X) :
    signal r x y w = -signal r y x w := by
  unfold signal potential
  simp only [Function.comp_apply]
  cases r.globe w <;> simp

lemma start (clean : r.Clean) (world : r.World)
    (t : Twins U (r.b x) (r.b y) l) (i : deck r.b ⊕ deck r.b) (z : Circle) :
    signal r x y ((r.duo x y (l-6) i).read 0 z) + (gain r x y l + 5) ≤
      (2 * gain r x y l + 12) * poles 0 1 i := by
  unfold gain
  cases i with
  | inl γ =>
    have e := (abs_le.mp (read_left clean world t γ z (a := l-6) (b := 0) (by linarith))).2
    simp only [Roof.duo,poles,Sum.elim_inl,mul_zero]
    linarith only [e]
  | inr γ =>
    have ts : Twins U (r.b y) (r.b x) l := ⟨t.right,t.left,by rw [dist_comm];exact t.sep⟩
    have e := (abs_le.mp (read_left clean world ts γ z (a := l-6) (b := 0) (by linarith))).1
    rw [dist_comm (r.b y : ℂ)] at e
    simp only [Roof.duo,poles,Sum.elim_inr,mul_one,flip r x y]
    linarith only [e]

lemma endpt (clean : r.Clean) (world : r.World)
    (t : Twins U (r.b x) (r.b y) l) (γ : deck r.b) (z : Circle) :
    2 ≤ signal r x y ((r.duo x y (l-6) (.inl γ)).read 4 z) + (gain r x y l + 5) := by
  have e := (abs_le.mp (read_left clean world t γ z (a := l-6) (b := 4) (by linarith))).1
  simp only [Roof.duo,Sum.elim_inl,gain]
  linarith only [e]

lemma gain_pos (t : Twins U (r.b x) (r.b y) l) : 0 < gain r x y l :=
  (Real.log_pos one_lt_two).trans_le (gain_le t)

lemma puff_eq (r : Roof p) (x y : r.T) (l w : ℝ) :
    puff (r.duo x y l) w = r.duo x y (l+w) := by
  funext i
  cases i <;> rfl

variable [MeromorphicJets.ImmersionExistence]

theorem in_flux [Portage] (world : r.World) (t : Twins U (r.b x) (r.b y) l) (γ : deck r.b) :
    Real.pi / (2 * gain r x y l + 12) ≤ influx (r.duo x y (l-6)) (poles 0 1) (.inl γ) := by
  let P := r.duo x y (l-6)
  let i : deck r.b ⊕ deck r.b := .inl γ
  let D := 2 * gain r x y l + 12
  have pos := gain_pos t
  have hD : 0 < D := by unfold D; positivity
  have c := Portage.clean r
  have big : Legal (puff P 4) := by
    unfold P
    rw [puff_eq]
    exact c.duo_legal (Portage.twins_mono t (by linarith))
  have hp : Legal P := big.puff_base (by norm_num)
  have width : Width P i 4 := big.width (by norm_num) i
  let f := SurfaceEnergy.fill P (poles 0 1)
  have hf : Filled P (poles 0 1) f := hp.filled _
  have low (z : Circle) : 2 / D ≤ f ((P i).read 4 z) := by
    apply (div_le_iff₀' hD).mpr
    exact (endpt c world t γ z).trans (barrier hp hf (signal_sh c world)
      (start c world t) (width.read_sea hp ⟨by norm_num,le_rfl⟩ z) (width.read_bay le_rfl z))
  change _ ≤ influx P (poles 0 1) i
  rw [rim_influx hp hf width]
  have co := hf.continuous.comp (Port.sound.continuous_read width.sound)
  have h := integral_mono (μ := circleMeasure) (integrable_const (2 / D))
    (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun z => low z)
  simp only [integral_const,probReal_univ,one_smul] at h
  simp only [i,poles,Sum.elim_inl,sub_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi/4))
  exact le_of_eq (by unfold D;ring)

end AbsoluteHodge.Bridge.K1.Dipole
