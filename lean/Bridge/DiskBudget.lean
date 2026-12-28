module
public import Bridge.DiskScale
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open SchwarzBounds Filter LimitStates FlagInterpolation TransverseCharts Station Metric MeasureTheory SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology ContDiff Alphabet

variable [Digit] [Arena.Facts] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    [Fintype I] [DecidableEq I] {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I}
    {F : Ω → ℂ → Tape ℂ I}

omit [Digit] [Arena.Facts] in
lemma disk_integral_nonneg {X : Type*} [PseudoMetricSpace X] {T : Form X}
    (ht : T.Local) {x : ℂ → X} {L : NNReal} (h : LipschitzOnWith L x (closedBall 0 1)) :
    0 ≤ ∫ z in ball 0 1, T.cost x z := by
  apply integral_nonneg_of_ae
  have l : LocallyLipschitzOn (ball 0 1) x :=
    fun _ _ => ⟨_,_,self_mem_nhdsWithin,h.mono ball_subset_closedBall⟩
  filter_upwards [ht.le isOpen_ball l]
    with z hz
  have a := (neg_le_abs (T.beta x z)).trans (hz.trans (mapJac_le_dirichlet_one ..))
  unfold Form.cost
  exact neg_le_iff_add_nonneg.mp a

set_option maxHeartbeats 410000
variable [Schwarz] [Vec.Density]

theorem frame_budget
    {T₀ : ∀ u, Form (ComplexState (B.arena u) t I)} (appr : ∀ u, Vec.Appraisal (T₀ u))
    (s : S.Pitched P σ) (m : Vec.Matches P) (hp : InScale S.N p)
    (cam : Camera B.U F p g)
    {x : ∀ u, ℂ → ComplexState (B.arena u) t I}
    (hx : ∀ᶠ u in B.U, x u = picture S p g u ∨
      ∃ D : Matrix I I ℂ, IsUnit D ∧ x u = fun z => (picture S p g u z).wire D) :
    InBudget S x := by
  obtain ⟨C,hc⟩ := cam
  obtain ⟨r,hr,env,lim⟩ := edge_envelope s hp
  have b := frame_estimates (x := x) (F := F) (g := g) (C := C) (r := r) s m hp hc hr env hx
  constructor
  · exact rescale_lip (x := x) (C := C) s ((b T₀ appr).mono fun _ h => h.1)
  intro T ht
  refine rescale_energy (S := S) (r := r)
    (J := fun u => ∫ z in ball 0 1, (T u).cost (x u) z) (A := Vec.tag I * (C^2)^2 * Real.pi) lim ?_
  filter_upwards [b T ht] with u a
  exact ⟨disk_integral_nonneg (ht u).valid.toLocal a.1,a.2⟩

theorem camera_budget
    {T₀ : ∀ u, Form (ComplexState (B.arena u) t I)} (appr : ∀ u, Vec.Appraisal (T₀ u))
    (s : S.Pitched P σ) (m : Vec.Matches P) (hp : InScale S.N p)
    (cam : Camera B.U F p g) : Budget S P p g := by
  refine ⟨frame_budget appr s m hp cam (.of_forall fun _ => .inl rfl), ?_,
    camera_lowering s hp cam⟩
  intro D h
  exact frame_budget appr s m hp cam (h.mono fun u d => .inr ⟨D u,d,rfl⟩)

end AbsoluteHodge.Bridge.PP
