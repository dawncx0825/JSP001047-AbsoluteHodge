module
public import Bridge.ScreenPPForge
public import Bridge.ScreenPPTrace

/-! Keep the clipping threshold explicit in the path proof. One rate then works for every batch and every activated seed at the fixed grid size. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open LimitStates Filter SweepEstimates Grid
open scoped Kinetic Compass Season Stoker Aura

attribute [local instance] FullBandLaws.holds
section
variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {o : Oven B}
    {t : Therm} {a : Activation B} {P : PairGauge}

variable [Aura] [∀ i, (B.arena i).Spry]

lemma clipped_path_at (p : Pilot o P a) (u : Inside t) :
    ∃ (b : Bond) (x : ℤ → ComplexBandFamily B t Unit),
      Grid.Path P o.K (a.N t) (a.P t) b (load o.C) x := by
  obtain ⟨z,g,h,e,f⟩ := slow_path p
  let x := fun i => u.trim (z i)
  have costs : Costs o P x := by
    intro i
    have sw := Held.sweep p.wt (g i) (g (i+1)) (h i)
    have k := Soil.of_trace p.wt
    exact (((sw.slice p.matchesP k u.low).2).slice p.matchesP k u.high).1
  have h₀ : (x 0).obj = a.N t := u.trim_eq p.inc.minus ((g 0).good p.wt) p.dim.minus_edge.pure e
  have h₁ : (x 1).obj = a.P t := u.trim_eq p.inc.plus ((g 1).good p.wt) p.dim.plus_edge.pure f
  have next : Costs o P (fun i => x (i+1)) := fun i => costs (i+1)
  have left (i : ℤ) (s : ℝ) (hs : 0 ≤ s) :
      (x i).obj.Dshift s (x (i+1)).obj = (a.N t).Dshift s (a.P t) := by
    simpa only [zero_add,h₀,h₁] using shift_line p.matchesP p.wt costs next hs i
  have right (i : ℤ) (s : ℝ) (hs : 0 ≤ s) :
      (x (i+1)).obj.Dshift s (x i).obj = (a.P t).Dshift s (a.N t) := by
    simpa only [zero_add,h₀,h₁] using shift_line p.matchesP p.wt next costs hs i
  have d := p.inc.diamond t u.width
  obtain ⟨b,c⟩ := u.trim_close o p.wt
  refine ⟨b,x,(fun i => c _ (g i)),(fun i => u.trim_maxwell (g i)),
    (fun i j => u.trim_shear p.wt (g i) (g j)),(fun j => (costs j).cost),h₀,h₁,?_,?_,?_,?_⟩
  · intro j
    rw [← FullBand.Dshift_zero,left j _ le_rfl,FullBand.Dshift_zero,d.D']
  · intro j
    rw [← FullBand.Dshift_zero,right j _ le_rfl,FullBand.Dshift_zero,d.D]
  · exact fun j => (shift_sq d.D' d.D (left j) (right j)).trans d.sq
  · apply reverse_path p.matchesP p.wt costs
    rw [h₀,h₁]
    exact d.shows_p.conj.eq.symm

end

variable [Digit] {N : ℕ}

def WorksAt (N : ℕ) (t : Therm) (speed : ℕ → ℝ) : Prop :=
  ∀ {Ω : Type} (B : Batch Ω) [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {K : LogScale B.U} {a : Activation B} {P : PairGauge},
    Vec.Matches P → a.ActivatedSeed K → ∀ r : SurfaceMetric.LevelThreeModel, a.Theta K r.p →
    RankTwo B P K → Signs P B K t → ∃ W : Square B t, a.Mark W ∧ Built P K N speed W

theorem common_speed [Aura] [Vec.Flat] {t : Therm} (u : Inside t) (hn : 1 ≤ N) :
    ∃ speed, WorksAt N t speed := by
  obtain ⟨C,hC⟩ := ((lengthBounds_holds (inferInstance : Compass)).threshold
    (CuspComparison.bound Therm.unit)).exists
  obtain ⟨R,ac⟩ := orbital_rates.across t.width
  refine ⟨pathSpeed R (load C) N,?_⟩
  intro Ω B _ _ K a P hp seed r hh rank s
  have ha := traced_seed seed
  have h : Pilot (Oven.mk K C) P a :=
    ⟨hp,CuspComparison.bound,ha,r,hh,(hC rfl B K a ha).1⟩
  obtain ⟨b,x,q⟩ := clipped_path_at h u
  have z := (conservation_holds (inferInstance : Compass)).conserves hp B ha.trace
  obtain ⟨W,m,ok,_⟩ := grid_from_path ha (ac B hp le_rfl) s hn u.width rank z q
  exact ⟨W,m,ok⟩

end AbsoluteHodge.Bridge.PP
