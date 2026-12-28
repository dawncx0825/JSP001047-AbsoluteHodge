module
public import Bridge.OrbitRealReachVia
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath

/-! The unique compatible lift is a continuous functor, evaluated on each finite cover using just its own center. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    (D : Centers T) {x y z : C.sky}

def rise (x y : C.sky) (a : BaseRoute x y) : EdgeRoute T x y := (Matches.lift D x y a).choose

theorem rise_matches (a : BaseRoute x y) : Matches D (x := x) (y := y) a (rise D x y a) :=
  (Matches.lift D x y a).choose_spec

theorem rise_trans (a : BaseRoute x y) (b : BaseRoute y z) :
    rise D x z (a.trans b) = (rise D x y a).trans (rise D y z b) :=
  Matches.unique D (rise_matches D _) (Matches.trans D (rise_matches D a) (rise_matches D b))

theorem rise_walk (x y : C.sky) :
    rise D x y (walk (base x) (base y)) = walk (edge T x) (edge T y) :=
  Matches.unique D (rise_matches D _) (Matches.motion D x y)

theorem rise_cont (x y : C.sky) : Continuous (rise D x y) := by
  refine Site.FPath.continuous_of_trSol ?_
  intro A _ _ _ _ s g
  let B := FiniteEtale.of C.W.A A
  let u := EtalePathAction.read (C.W.loc (edge T x)).toRingHom s
  have lc := Hall.Route.locallyConstant_sol (H := H) (A := (D B).E)
    (x := H.loc (base x)) (y := H.loc (base y))
  filter_upwards [lc.eventually_eq g] with a ha
  apply (EtalePathAction.read (C.W.loc (edge T y)).toRingHom).injective
  change (rise D x y a).sol u = (rise D x y g).sol u
  apply ((D B).link y).injective
  exact (rise_matches D a B u).trans
    ((congrArg (fun e => Equiv.toFun e ((D B).link x u)) ha).trans (rise_matches D g B u).symm)

end AbsoluteHodge.Bridge.Disk.Shore
