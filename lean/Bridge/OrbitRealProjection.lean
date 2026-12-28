module
public import Bridge.OrbitRealDelta
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiCoordinates
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-! A continuous map over the varying parameter space suffices to
compare ordinary cohomology of the pencil and absolute Betti markings.
No path transport compatibility is assumed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves
open scoped unitInterval

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}

structure Projection (P : VanPacket X B) (g : C(S,P.good))
    (l : C(S,W.Pt)) (Y : SchFT W.A) where
  src : C(P.probe g,Y.X.pt ℂ)
  square (q : P.probe g) : Y.π.pt (src q) = W.seat (l q.val.2)

namespace Projection

variable (D : Projection P g l Y)

def atPoint (t : S) : C(P.Y (g t),Y.pt (W.seat (l t))) where
  toFun y := ⟨_,D.square (P.atFiber g t rfl y)⟩
  continuous_toFun := (D.src.continuous.comp (P.atFiber g t rfl).continuous).subtype_mk _

variable {t : S} (r : Path t t)
    (a : C(↑I,W.Mark)) (ha : ∀ i, W.loc (a i) = l (r i))

def move : C(P.probe (r.map g.continuous).toContinuousMap,P.probe g) where
  toFun q := ⟨(q.val.1,r q.val.2),q.property⟩
  continuous_toFun := by fun_prop

def pathProbe : C(P.probe (r.map g.continuous).toContinuousMap,
    (SFT.anProbe ((W.seat.comp W.loc).comp a)).obj Y) where
  toFun q := ⟨(D.src (move (P := P) (g := g) r q),q.val.2),
    (D.square _).trans (congrArg W.seat (ha _).symm)⟩
  continuous_toFun := by fun_prop

variable {n : ℤ}

def read (t : S) {x : W.Pt} (e : x = l t)
    (u : (Cell.single Y).HB (W.seat x) ℚ n) : cohom ℚ (P.Y (g t)) n :=
  pullH ℚ (D.atPoint t) n
    (Cell.singleB (W.seat (l t)) ℚ n Y (Marking.remark e u))

def readPath (u : (Cell.single Y).probeB ((W.seat.comp W.loc).comp a) ℚ n) :
    cohom ℚ (P.probe (r.map g.continuous).toContinuousMap) n :=
  pullH ℚ (D.pathProbe r a ha) n
    (Cell.singleS (SFT.anProbe ((W.seat.comp W.loc).comp a)) ℚ n Y u)

end Projection
end AbsoluteHodge.Bridge.Disk
