module
public import Bridge.OrbitRealMarkedInertia
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizationOperations

/-! The marking shift from z to z+r is the r-th power of inertia. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) {x : H.Mark} {z : ℂ}

theorem shift_power {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (V : ArithmeticSystem p C.W I) (hz : C.Good x z) (r : ℕ) :
    C.Good x (z+r) ∧ ∃ e : C.W.loc (T.atZ x z) = C.W.loc (T.atZ x (z+r)),
      V.shift _ _ e = (T.mon V)^r := by
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    obtain ⟨g,e,eq⟩ := ih
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨g.step,e.trans (T.loc_step g),?_⟩
    rw [V.shift_trans _ _ _ e (T.loc_step g),eq,pow_succ',← T.mon_shift V g]

def spiral {ε : ℝ} (x : H.Mark) (r : ℕ)
    (good : ∀ z : sector ε, C.Good x (z.val*r)) :
    C(sector ε,C.W.Mark) :=
  T.onSky.comp ⟨fun z => ⟨(x,z.val*r),good z⟩,by fun_prop⟩

theorem spiral_end {ε : ℝ} (w : sector ε) (r : ℕ)
    (good : ∀ z : sector ε, C.Good x (z.val*r))
    {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (V : ArithmeticSystem p C.W I) :
    ∃ e : C.W.loc (spiral T x r good w) = C.W.loc (spiral T x r good (skyStep w)),
      V.shift _ _ e = (T.mon V)^r := by
  change ∃ e : C.W.loc (T.atZ x (w.val*r)) = C.W.loc (T.atZ x ((w.val+1)*r)),
    V.shift _ _ e = (T.mon V)^r
  rw [add_mul,one_mul]
  exact (shift_power T V (good w) r).2

end AbsoluteHodge.Bridge.Disk.Layers.Front
