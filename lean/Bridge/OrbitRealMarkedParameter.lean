module
public import Bridge.OrbitRealSpecializes
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! The geometric frame determines the parameter at every complex
point of the cage, including points outside the original path. -/
@[expose] public noncomputable section
set_option maxHeartbeats 730000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    {c : Bubble O.σ} {r : ℕ}

include Y in
theorem fiber_point (t : O.D.family.good) : Nonempty (O.D.family.Y t) := by
  let x := H.seat (H.loc H.zero)
  have et : (Cuts.base H).pt x = ratCx := Subsingleton.elim ..
  have := O.L.conn
  obtain ⟨v⟩ : Nonempty ((O.L.Z.baseChange (Cuts.base H)).pt x) :=
    Nonempty.map ((O.L.Z.cart (Cuts.base H)).pb.anHomeomorph et).symm inferInstance
  have : PathConnectedSpace O.D.family.good :=
    isPathConnected_iff_pathConnectedSpace.mp O.D.family.path_good
  exact ⟨O.D.family.packet.route (PathConnectedSpace.somePath t (P.g P.t))
    (Projection.endpoint P.M P.b P.e Y.det.c Y.det.i v)⟩

abbrev parameter (P : O.D.Platform H) : C(P.C.W.Pt,O.D.family.good) :=
  P.M.g.comp P.C.W.seat

include Y in
theorem parameter_eq (w : P.C.W.Pt) :
    (parameter P w).val = Cultivation.P.coordinates O.σ (P.χ.pt (P.C.W.seat w)) := by
  obtain ⟨v,hv⟩ := fiber_point Y (parameter P w)
  obtain ⟨x,hx,ex⟩ := @(P.M.slice.bij (P.C.W.seat w)).2.2 v hv
  have e := (P.frame.bijOn_pt (P.C.W.seat w)).1 hx
  rw [← hv,← ex]
  exact congrArg (Cultivation.P.coordinates O.σ) e

omit [Digit] [Analytic.Connectivity] [AnalyticMoves] in
theorem power_read (C : Cage H) (w : C.W.Pt) (r : ℕ) :
    (Cuts.stage C ≫ Centered.power r).pt (C.W.seat w) = Centered.evaluate ((w C.w)^r) := by
  rw [Scheme.pt.pt_comp,Cuts.read]
  unfold Centered.power Centered.evaluate
  rw [Sp.map_pt,Sp.toRingHom_pt]
  apply congrArg Sp.pt
  apply Polynomial.ringHom_ext <;> simp

include Y in
theorem parameter_at (h : Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ)
    (w : P.C.W.Pt) :
    (w P.C.w)^r ∈ c.safe O.D.good ∧ (parameter P w).val = c.val ((w P.C.w)^r) := by
  have m := Centered.unwind h
  have a : Trial.Match c (Cuts.stage P.C ≫ Centered.power r) P.χ := ⟨m.unit,m.s,m.t⟩
  obtain ⟨u,v⟩ := a.val _ _ (power_read P.C w r)
  have eq := (parameter_eq Y w).trans v
  exact ⟨⟨u,eq ▸ (parameter P w).property⟩,eq⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
