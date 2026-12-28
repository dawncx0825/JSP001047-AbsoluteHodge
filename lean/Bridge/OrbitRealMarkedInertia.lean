module
public import Bridge.OrbitRealMarkedSky

/-! The ramified family yields a single injective map in marked
coordinates over all sufficiently high logarithmic sectors, and the
local inertia of the primitive quotient fixes its image pointwise. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [AnRegular]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    (N : Nearby.Extension F.special F.pad.r)
    {c : Bubble O.σ} {r : ℕ} (T : P.C.TangentialMarking)

structure CuspMap where
  ε : ℝ
  pos : 0 < ε
  near : ∀ p : Thin P.C ε, Near P N (blade T ε p)
  i : subH ℚ F.bdry F.pad.r →ₗ[ℚ] (Fin Y.det.n → ℚ)
  injective : Function.Injective i
  reads (p : Thin P.C ε) : markedPrimitive Y (near p) = i

namespace CuspMap
variable {Y N T} (S : CuspMap Y N T)

theorem fixed (v : subH ℚ F.bdry F.pad.r) :
    (T.mon Y.det.V.toArithmeticSystem).val *ᵥ S.i v = S.i v := by
  obtain ⟨z,hz⟩ := sector_nonempty (lt_min (P.C.r_pos T.cusp (H.loc H.zero)) S.pos)
  let a : Thin P.C S.ε := ⟨(H.zero,z),lt_min_iff.mp hz⟩
  let b : Thin P.C S.ε :=
    ⟨(H.zero,z+1),a.property.1.step,by
      change ‖q (z+1)‖ < S.ε;rw [q_add_one];exact a.property.2⟩
  have h := primitive_shift Y (S.near a) (S.near b) (T.loc_step a.property.1) v
  rw [S.reads,S.reads] at h
  rw [T.mon_shift _ a.property.1]
  exact h

end CuspMap

theorem cusp_map [Purity] (wl : WeakLefschetz.Compact)
    (j : Arc.BoundaryJet c) (o : 1 ∈ c.safe O.D.good) (hr : r ≠ 0)
    (h : Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ) :
    Nonempty (CuspMap Y N T) := by
  obtain ⟨ε,hε,near⟩ := thin_near Y N T j hr h
  have := thin_connected T.cusp hε
  let R := min (P.C.r (H.loc H.zero)) ε
  have hR : 0 < R := lt_min (P.C.r_pos T.cusp _) hε
  obtain ⟨b,hb,nb,_,faithful⟩ :=
    specializes_at P N wl j o (ball 0 (R^r)) (ball_mem_nhds _ (pow_pos hR _))
  obtain ⟨z,hz,rfl⟩ := thin_cover T hε H.zero hr nb (mem_ball_zero_iff.mp hb)
  let a : Thin P.C ε := ⟨(H.zero,z),hz⟩
  obtain ⟨ok,eq⟩ := marked_parameter Y T h hz.1
  have wb : WeakLefschetz.Boundary :=
    WeakLefschetz.Boundary.assemblyStep inferInstance inferInstance wl
  refine ⟨⟨ε,hε,near,markedPrimitive Y (near a),mark_faithful Y wb (near a) ok eq faithful,?_⟩⟩
  intro p
  let r := PathConnectedSpace.somePath p a
  exact primitive_const Y (near p) (near a) (r.map (blade T ε).continuous) (fun t => near (r t))

end AbsoluteHodge.Bridge.Disk.Layers.Front
