module
public import Bridge.OrbitRealMarkedGate

/-! On a connected, uniformly thinned logarithmic sector, all
ambient extensions have the same marked coordinates. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable {H : Hall} {C : Cage H} {ε : ℝ}

def Thin (C : Cage H) (ε : ℝ) : Set (H.Mark × ℂ) :=
  {p | C.Good p.1 p.2 ∧ ‖q p.2‖ < ε}

theorem thin_connected (hc : C.cusp) (hε : 0 < ε) :
    SimplyConnectedSpace (Thin C ε) := by
  let r (x : H.Mark) := min (C.r (H.loc x)) ε
  have e : Thin C ε = {p : H.Mark × ℂ | p.2 ∈ sector (r p.1)} :=
    Set.ext fun x => lt_min_iff.symm
  rw [e]
  exact simplyConnected_sectors ((C.continuous_r.comp H.loc.continuous).min continuous_const)
    (fun x => lt_min (C.r_pos hc _) hε)

def blade (T : C.TangentialMarking) (ε : ℝ) : C(Thin C ε,C.W.Mark) :=
  T.onSky.comp (Support.inc (fun _ h => h.1))

theorem thin_cover (T : C.TangentialMarking) (hε : 0 < ε)
    (x : H.Mark) {r : ℕ} (hr : r ≠ 0) {b : ℂ} (hb : b ≠ 0)
    (small : ‖b‖ < (min (C.r (H.loc x)) ε)^r) :
    ∃ z, (x,z) ∈ Thin C ε ∧ (q z)^r = b := by
  obtain ⟨u,e⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero hr)
  have un : u ≠ 0 := by rintro rfl;rw [zero_pow hr] at e; exact hb e.symm
  have su : ‖u‖ < min (C.r (H.loc x)) ε := by
    by_contra! h
    apply not_le.mpr small
    rw [← e,norm_pow]
    exact pow_le_pow_left₀ (le_min (C.r_pos T.cusp _).le hε.le) h _
  obtain ⟨z,hz⟩ := surj_lid (r := min (C.r (H.loc x)) ε) ⟨u,un,su⟩
  exact ⟨z.val,lt_min_iff.mp z.property,(congrArg (fun v => v^r)
    (show q z.val = u from congrArg Subtype.val hz)).trans e⟩

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {P : O.D.Platform H} (Y : Output O P)
    (N : Nearby.Extension F.special F.pad.r)
    {c : Bubble O.σ} {r : ℕ} (T : P.C.TangentialMarking)

include Y in
theorem marked_parameter (h : Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ)
    {x : H.Mark} {z : ℂ} (g : P.C.Good x z) :
    ∃ ok : (q z)^r ∈ c.safe O.D.good, overMark P.M (T.atZ x z) = O.D.pick ok := by
  obtain ⟨ok,eq⟩ := parameter_at Y h (P.C.W.loc (T.atZ x z))
  rw [T.w _ _ g] at ok eq
  exact ⟨ok,Subtype.ext eq⟩

omit [Digit] [Analytic.Connectivity] [AnalyticMoves] in
theorem radius_power {f : ℂ → Prop} (g : ∀ᶠ u in 𝓝 (0:ℂ), f u) (hr : r ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u‖ < ε → f (u^r) := by
  have tr : Tendsto (fun u : ℂ => u^r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow hr] using (Filter.tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).pow r
  obtain ⟨ε,hε,k⟩ := Metric.mem_nhds_iff.mp (tr g)
  exact ⟨ε,hε,fun u hu => k (mem_ball_zero_iff.mpr hu)⟩

omit [Digit] in
theorem near_of_hit {s : P.C.W.Mark} {z : ℂ} (ok : z ∈ c.safe O.D.good)
    (e : overMark P.M s = O.D.pick ok) (k : Centered.locus O.A c z ⊆ N.U) :
    Near P N s := by
  unfold Near
  rw [e]
  exact fun y => k (O.D.hit ok y)

include Y in
theorem thin_near (j : Arc.BoundaryJet c) (hr : r ≠ 0)
    (h : Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Thin P.C ε, Near P N (blade T ε a) := by
  have g := Centered.tube O.A j N.op (fun _ hx => N.sub hx)
  obtain ⟨ε,hε,k⟩ := radius_power g hr
  refine ⟨ε,hε,fun a => ?_⟩
  obtain ⟨ok,eq⟩ := marked_parameter Y T h a.property.1
  have k' : Centered.locus O.A c ((q a.val.2)^r) ⊆ N.U :=
    fun x => k (q a.val.2) a.property.2 x
  exact near_of_hit N ok eq k'

end AbsoluteHodge.Bridge.Disk.Layers.Front
