module
public import Bridge.OrbitRealReachDock

/-! The center of each finite cover gives the full continuous p-adic system on the base. Its Betti shift is the ordinary change of markings at identical parameter. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}

abbrev beam (T : C.TangentialMarking) (s : H.Mark) : C.sky :=
  ⟨(s,(sector_nonempty (C.r_pos T.cusp (H.loc s))).choose),
    (sector_nonempty (C.r_pos T.cusp (H.loc s))).choose_spec⟩

theorem beam_eq {s t : H.Mark} (e : H.loc s = H.loc t) :
    (beam T s).val.2 = (beam T t).val.2 :=
  congrArg (fun x => (sector_nonempty (C.r_pos T.cusp x)).choose) e

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (V : ArithmeticSystem p C.W I)

def reachSystem : ArithmeticSystem p H I where
  tr s t a := V.tr _ _ (rise D (beam T s) (beam T t) a)
  shift s t e := V.shift _ _ (edge_eq (T := T) (x := beam T s) (y := beam T t) e (beam_eq e))
  continuous_tr s t := (V.continuous_tr _ _).comp (rise_cont D _ _)
  tr_trans s t u r r' := by
    rw [rise_trans D (y := beam T t),V.tr_trans]
  tr_sail s t q := by
    rw [← walk_eq q]
    change V.tr _ _ (rise D (beam T s) (beam T t)
      (walk (base (beam T s)) (base (beam T t)))) = 1
    rw [rise_walk]
    exact V.tr_sail ..
  tr_dock s t e := by
    rw [rise_dock D (x := beam T s) (y := beam T t) e (beam_eq e)]
    exact V.tr_dock ..

theorem reach_value (x y : C.sky) (a : BaseRoute x y) :
    (reachSystem D V).tr (base x) (base y) a =
      V.tr (edge T x) (edge T y) (rise D x y a) := by
  let u := beam T (base x)
  let v := beam T (base y)
  have e : a = ((walk (base u) (base x)).trans a).trans (walk (base y) (base v)) := by
    change a = ((walk (base x) (base x)).trans a).trans (walk (base y) (base y))
    rw [walk_self,walk_self,Site.FPath.refl_trans,Site.FPath.trans_refl]
  change V.tr _ _ (rise D u v a) = _
  conv_lhs => rw [e]
  rw [rise_trans D (y := y),rise_trans D (y := x),V.tr_trans _ (edge T y),V.tr_trans _ (edge T x),
    rise_walk,rise_walk]
  have h (s t : C.W.Mark) : V.tr s t (walk s t) = 1 := V.tr_sail ..
  rw [h,h,one_mul,mul_one]

end AbsoluteHodge.Bridge.Disk.Shore
