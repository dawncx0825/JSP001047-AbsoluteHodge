module
public import Bridge.OrbitRealMarkedShift

/-! Connecting any near mark to the gate identifies the special
class in primitive coordinates with the injective transfer constructed
from the central fiber. -/
@[expose] public noncomputable section
set_option maxHeartbeats 810000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    {N : Nearby.Extension F.special F.pad.r}
    {s : P.C.W.Mark} {c : Bubble O.σ} {z : ℂ}

omit [Digit] in
theorem at_gate (P : O.D.Platform H) : overMark P.M P.C.W.zero = P.g P.t :=
  (congrArg (parameter P) P.e).trans (P.b P.t)

def toGate (h : Near P N s) (ok : z ∈ c.safe O.D.good)
    (e : overMark P.M s = O.D.pick ok) (r : Path s P.C.W.zero) :
    Passage P N c z where
  good := ok
  near y := (restricted_eq h e y) ▸ (restricted h e y).property
  walk := (r.map (overMark P.M).continuous).cast e.symm (at_gate P).symm

theorem read_gate (h : Near P N s) (ok : z ∈ c.safe O.D.good)
    (e : overMark P.M s = O.D.pick ok) (r : Path s P.C.W.zero) (x : F.Middle) :
    (tame P.M.slice P.b).decode Y.m P.e (markedVec Y h x) = (toGate h ok e r).sp x := by
  have a : restricted h e = (toGate h ok e r).inclusion :=
    ContinuousMap.ext fun w => Subtype.ext (restricted_eq h e w)
  have q := (columns_path P.M Y.m e (at_gate P) r (markedVec Y h x)).symm
  rw [read_restricted Y h e,a] at q
  exact (columns_decode P.M Y.m P.b P.e _).symm.trans q

theorem mark_passage [AnRegular] (h : Near P N s) (ok : z ∈ c.safe O.D.good)
    (e : overMark P.M s = O.D.pick ok) (r : Path s P.C.W.zero) :
    markedPrimitive Y h = transfer Y (toGate h ok e r).sp := by
  let k := LinearEquiv.ofBijective _ ((tame P.M.slice P.b).decode_bijective
    (tame_homeo P.M.slice P.b P.t) Y.m P.e)
  have hv (u : F.Middle) : k.symm ((toGate h ok e r).sp u) = markedVec Y h u :=
    k.symm_apply_eq.mpr (read_gate Y h ok e r u).symm
  refine LinearMap.ext fun x => ?_
  let v := F.central ℚ F.pad.r x
  change Y.det.u.β *ᵥ (fun i => markedVec Y h v i.1) =
    Y.det.u.β *ᵥ (fun i => k.symm ((toGate h ok e r).sp v) i.1)
  rw [hv]

theorem mark_faithful [AnRegular] [Purity] (wl : WeakLefschetz.Boundary)
    (h : Near P N s) (ok : z ∈ c.safe O.D.good) (e : overMark P.M s = O.D.pick ok)
    (faithful : ∀ L : Passage P N c z, Specializes P L.sp) :
    Function.Injective (markedPrimitive Y h) := by
  rw [mark_passage Y h ok e (PathConnectedSpace.somePath s P.C.W.zero)]
  exact faithful_transfer Y wl (faithful _)

end AbsoluteHodge.Bridge.Disk.Layers.Front
