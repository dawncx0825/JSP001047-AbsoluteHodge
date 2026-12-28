module
public import Bridge.OrbitRealReachShift

/-! The same markings control the arithmetic transport, the Hodge filtration and the monodromy weight filtration at the cusp. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (V : ArithmeticSystem p C.W I)

theorem shift_commute (s t : H.Mark) (e : H.loc s = H.loc t) :
    (reachSystem D V).shift s t e * T.mon V =
      T.mon V * (reachSystem D V).shift s t e := by
  obtain ⟨u,g⟩ := C.exists_good T.cusp s
  have k : C.Good t u := by rw [Cage.Good,← e];exact g
  calc
    _ = V.shift (T.atZ s u) (T.atZ t (u+1)) ((T.loc_step g).trans (same_location e g.step k.step)) := by
      rw [shift_at D V e g.step k.step,T.mon_shift V g,V.shift_trans _ _ _ (T.loc_step g) (same_location e g.step k.step)]
    _ = _ := by
      rw [shift_at D V e g k,T.mon_shift V k,V.shift_trans _ _ _ (same_location e g k) (T.loc_step k)]

open Groups
theorem shift_mhs {w : ℤ} (Y : HodgeSystem p C.W I) (s t : H.Mark)
    (e : H.loc s = H.loc t) {M N : MHS I} (h : SchwarzBounds.Limit w (T.monC Y) (T.flag Y s) M)
    (k : SchwarzBounds.Limit w (T.monC Y) (T.flag Y t) N) :
    M.IsHom N (((reachSystem D Y.toArithmeticSystem).shift s t e).val.map (algebraMap ℚ ℂ)) := by
  refine h.isHom k (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩) ?_ ?_
  · unfold Cage.TangentialMarking.monC
    rw [← Matrix.map_mul,← Matrix.map_mul]
    exact congrArg (fun g : GL I ℚ => g.val.map (algebraMap ℚ ℂ)) (shift_commute D _ s t e)
  · filter_upwards [C.eventually_good T.cusp s,C.eventually_good T.cusp t] with z a b
    rw [shift_at D _ e a b]
    exact (Y.morph _ _ _).map_F

theorem tuned {w : ℤ} (D : Centers T) {Y : HodgeSystem p C.W I} (v : Y.IntegralVariation w)
    (nil : IsNilpotent (T.monC Y - 1)) : ∃ U, T.Tuning w Y U := by
  choose M h using fun s => actual_limit (Layers.Front.plane_disk T v s) nil
  exact ⟨{ toArithmeticSystem := reachSystem D Y.toArithmeticSystem
           fiber := M
           weight := fun s t => funext fun j => ((h s).weight j).trans ((h t).weight j).symm
           morph := fun s t e => shift_mhs D Y s t e (h s) (h t) },
    v,reached D _,h⟩

end AbsoluteHodge.Bridge.Disk.Shore
