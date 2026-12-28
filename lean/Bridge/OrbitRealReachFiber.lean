module
public import Bridge.OrbitRealPowerFamily
public import Bridge.ScreenPPRoute
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathContinuity

/-! Finite test for tangential transport. Each cover may use its own finite étale extension at the center. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking)

abbrev base {C : Cage H} (x : C.sky) := x.val.1
abbrev edge (x : C.sky) := T.atZ x.val.1 x.val.2
abbrev BaseRoute {C : Cage H} (x y : C.sky) := H.Route (H.loc (base x)) (H.loc (base y))
abbrev EdgeRoute (x y : C.sky) := C.W.Route (C.W.loc (edge T x)) (C.W.loc (edge T y))

def walk {W : Hall} (s t : W.Mark) : W.Route (W.loc s) (W.loc t) :=
  W.sail ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map W.loc)

theorem walk_eq {W : Hall} {s t : W.Mark} (r : Path.Homotopic.Quotient s t) :
    walk s t = W.sail (r.map W.loc) :=
  congrArg (fun p : Path.Homotopic.Quotient s t => W.sail (p.map W.loc))
    (Subsingleton.elim _ _)

theorem walk_self {W : Hall} (s : W.Mark) : walk s s = .refl _ := by
  rw [walk_eq (.refl _)]
  simp

structure Center (B : FiniteEtale.{0} C.W.A) where
  E : FiniteEtale.{0} H.A
  link (x : C.sky) : Sol (C.W.loc (edge T x)).toRingHom B ≃ Sol (H.loc (base x)).toRingHom E
  moves (x y : C.sky) (u : Sol (C.W.loc (edge T x)).toRingHom B) :
    link y ((walk (edge T x) (edge T y)).sol u) =
      (walk (base x) (base y)).sol (link x u)
  acts (x y : C.sky) (σ : ℂ →+* ℂ)
    (h : ∀ a, σ (H.loc (base x) a) = H.loc (base y) a)
    (u : Sol (C.W.loc (edge T x)).toRingHom B) (v : Sol (C.W.loc (edge T y)).toRingHom B) :
    Follows (C.setting (base x) x.val.2) (C.setting (base y) y.val.2) σ
      u.toRingHom v.toRingHom → (link y v).toRingHom = σ.comp (link x u).toRingHom

abbrev Centers := ∀ B : FiniteEtale.{0} C.W.A, Center T B

variable {T} (D : Centers T) {x y z : C.sky}

def Matches (D : Centers T) (a : BaseRoute x y) (b : EdgeRoute T x y) : Prop :=
  ∀ B : FiniteEtale.{0} C.W.A, ∀ u : Sol (C.W.loc (edge T x)).toRingHom B,
    (D B).link y (b.sol u) = a.sol ((D B).link x u)

namespace Matches

theorem unique {a : BaseRoute x y} {b c : EdgeRoute T x y}
    (h : Matches D a b) (k : Matches D a c) : b = c := by
  apply EtalePathAction.line_ext
  intro B
  exact Equiv.ext fun u => (D B).link y |>.injective ((h B u).trans (k B u).symm)

theorem trans {a : BaseRoute x y} {b : EdgeRoute T x y}
    {a' : BaseRoute y z} {b' : EdgeRoute T y z}
    (h : Matches D a b) (k : Matches D a' b') :
    Matches D (x := x) (y := z) (a.trans a') (b.trans b') := by
  intro B u
  rw [Hall.Route.sol_trans,Hall.Route.sol_trans,Equiv.trans_apply,Equiv.trans_apply,k B,h B]

end Matches

end AbsoluteHodge.Bridge.Disk.Shore
