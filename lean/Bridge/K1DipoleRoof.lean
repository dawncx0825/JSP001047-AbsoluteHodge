module
public import Bridge.K1Dipole
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card

/-! The logarithmic ratio on a common covering. The estimates use only
the point separation and hold uniformly over the two complete fibres. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Dipole
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open SurfaceMetric SurfaceEnergy Set Filter Topology Metric TopologicalSpace

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
  {r : Roof p} {x y : r.T} {l : ℝ}

def gain (r : Roof p) (x y : r.T) (l : ℝ) : ℝ :=
  Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l

def signal (r : Roof p) (x y : r.T) :=
  potential (r.b x : ℂ) (r.b y : ℂ) ∘ r.globe

lemma center_eq (clean : r.Clean) (x : r.T) (l : ℝ) :
    (r.bin x l).center = r.cap.ι x := by
  change r.win x 0 = _
  rw [clean.apply,clean.clear.center]

lemma signal_sh (clean : r.Clean) (world : r.World) :
    SH (signal r x y) (sea (r.duo x y l)) := by
  refine (potential_sh _ _).comp_hol (fun z _ => world.hol z) ?_
  intro z hz
  constructor
  · intro h
    obtain ⟨γ,rfl⟩ := (world.fiber x z).mp h
    apply mem_sea.mp hz (.inl γ)
    rw [←center_eq clean _ l]
    exact (r.bin (γ.val x) l).center_mem_core
  · intro h
    obtain ⟨γ,rfl⟩ := (world.fiber y z).mp h
    apply mem_sea.mp hz (.inr γ)
    rw [←center_eq clean _ l]
    exact (r.bin (γ.val y) l).center_mem_core

lemma gain_le (t : Twins U (r.b x) (r.b y) l) : Real.log 2 ≤ gain r x y l := by
  have h := Real.log_le_log (by positivity) t.sep.le
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  exact le_sub_iff_add_le.mpr h

private lemma near {a b w : ℂ} {s : ℝ} (sep : 2 * Real.exp l < dist a b)
    (hw : ‖w‖ = Real.exp s) (le : s ≤ l) :
    |(Real.log ‖a+w-a‖ - Real.log ‖a+w-b‖) - (s - Real.log (dist a b))| ≤ 1 := by
  have wsmall : 2 * dist (a+w) a < dist a b := by
    rw [dist_eq_norm,add_sub_cancel_left,hw]
    exact lt_of_le_of_lt (by gcongr) sep
  have dp : 0 < dist a b := lt_trans (by positivity) sep
  let d := dist (a+w) b
  have dl : dist a b ≤ 2 * d := by
    unfold d
    linarith [dist_triangle_left a b (a+w)]
  have dh : d ≤ 2 * dist a b := by
    unfold d
    linarith [dist_triangle (a+w) a b]
  have dz : 0 < d := by linarith
  have lo := Real.log_le_log dp dl
  have hi := Real.log_le_log dz dh
  rw [Real.log_mul (by norm_num) dz.ne'] at lo
  rw [Real.log_mul (by norm_num) dp.ne'] at hi
  rw [add_sub_cancel_left,hw,Real.log_exp,←dist_eq_norm]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change |s - Real.log d - _| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem read_left (clean : r.Clean) (world : r.World)
    (t : Twins U (r.b x) (r.b y) l) (γ : deck r.b) (z : Circle) {a b : ℝ} (h : a+b ≤ l) :
    |signal r x y ((r.bin (γ.val x) a).read b z) - (a+b-Real.log (dist (r.b x : ℂ) (r.b y : ℂ)))| ≤ 1 := by
  let w := (r.bin (γ.val x) a).offset b z
  have hw : ‖w‖ = Real.exp (a+b) := Port.norm_offset _ _ _
  have ok : w ∈ (window r.b (γ.val x)).source := by
    apply clean.clear.ball _ (r := Real.exp l) (by rw [deck_act γ]; exact t.left)
    rw [mem_closedBall,dist_zero_right,hw]
    exact Real.exp_le_exp.mpr h
  have g (u : r.T) : r.globe (r.cap.ι u) = Sail.land (r.b u) :=
    (world.fiber u _).mpr ⟨1,rfl⟩
  change |potential _ _ (r.globe (r.win (γ.val x) w)) - _| ≤ _
  rw [clean.apply,g,at_land,clean.clear.add _ ok,deck_act γ]
  exact near t.sep hw h

end AbsoluteHodge.Bridge.K1.Dipole
