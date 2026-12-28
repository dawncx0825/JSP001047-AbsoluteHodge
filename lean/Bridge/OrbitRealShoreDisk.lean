module
public import Bridge.OrbitRealShoreSheets

/-! Over the marked base use the full root disk, including the zero section, for the finite cover under study. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (e : ℕ+)

def rootBall (C : Cage H) (e : ℕ+) : Set (H.Mark × ℂ) :=
  {x | ‖x.2‖ < rootRad (C.r (H.loc x.1)) e}

include T in
theorem ball_connected : SimplyConnectedSpace (rootBall C e) := by
  refine simplyConnected_fibers _ (fun s => ?_) (fun _ => 0) continuous_const ?_
  · simpa only [Metric.ball,dist_zero_right,rootBall,Set.mem_ofPred_eq] using
      convex_ball (0 : ℂ) (rootRad (C.r (H.loc s)) e)
  · intro s
    change ‖(0:ℂ)‖ < rootRad (C.r _) e
    rw [norm_zero]
    exact rootRad_pos (C.r_pos T.cusp _) e

instance : LocallyPathConnectedSpace (rootBall C e) := by
  have c : Continuous (fun p : H.Mark × ℂ => rootRad (C.r (H.loc p.1)) e) :=
    (C.continuous_r.comp (H.loc.continuous.comp continuous_fst)).rpow_const
      (fun _ => Or.inr (by positivity))
  exact (isOpen_lt continuous_snd.norm c).locallyPathConnectedSpace

def rootTop (x : C.sky) : rootBall C e :=
  ⟨(base x, q (x.val.2 / (e:ℕ))), (punctured_q_div e x.property).2⟩

theorem top_cont : Continuous (rootTop (C := C) e) := by
  unfold rootTop base
  fun_prop

def rootZero (s : H.Mark) : rootBall C e :=
  ⟨(s,0), show ‖(0:ℂ)‖ < rootRad (C.r (H.loc s)) e by
    rw [norm_zero]; exact rootRad_pos (C.r_pos T.cusp _) _⟩

theorem zero_cont : Continuous (rootZero T e) := by
  unfold rootZero
  fun_prop

abbrev chart := C.tab 0 (C.clearAt_hole T.cusp)
abbrev rootChart := (chart T).pow e
abbrev enter := ((chart T).toPow e).comp (C.toTab 0 (C.clearAt_hole T.cusp))

theorem open_ok (x : rootBall C e) :
    IsUnit ((rootChart T e).d.eval₂ (H.loc x.val.1).toRingHom x.val.2) := by
  rw [Tab.eval₂_pow_d,C.tab_unit_iff]
  intro i hi hn
  rw [map_zero,add_zero]
  have h := (norm_lt_rootRad (C.r_pos T.cusp (H.loc x.val.1)) e _).mp x.property
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (ne_of_apply_ne norm (((C.lt_r_iff.mp h).2 i hi hn).ne)))

def openPt (x : rootBall C e) :=
  (rootChart T e).ptHom (H.loc x.val.1).toRingHom x.val.2 (open_ok T e x)

def punctPt (x : C.sky) :=
  (rootChart T e).ptHomL (H.loc (base x)).toRingHom (q (x.val.2 / (e:ℕ)))
    (open_ok T e (rootTop e x)) (isUnit_iff_ne_zero.mpr (q_ne _))

end AbsoluteHodge.Bridge.Disk.Shore
