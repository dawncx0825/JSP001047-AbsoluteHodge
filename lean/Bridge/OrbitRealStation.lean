module
public import Bridge.OrbitRealFidelity
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFiber

/-! A marked geometric frame gives an actual station at every complex
endpoint. A class vanishing on the boundary cannot come from the
ambient space unless it is zero. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell

variable {F : Farm} {G : TameFamily F} {T : Scheme.{0}}
    {K : Cube (Fin F.n) ⥤ SFT T} (M : G.Frame K)
    {a : G.good} {x : T.pt ℂ} (e : M.g x = a)

def station : TameFamily.Station (G := G) (RingHom.id ℂ)
    (SFT.baseChangeDiag K x.hom) a where
  frame := M.bc (SFT.cartNat K x.hom)
  eqn := (M.g_bc (x.pt_hom_id)).trans e

theorem boundary_zero (u : cohom ℚ (G.Y a) F.r)
    (h : pullH ℚ (M.j.an x) F.r (pullH ℚ (M.point e) F.r u) = 0) :
    pullH ℚ (subVal (G.outer a)) F.r u = 0 := by
  apply (pullH_bijective ℚ _ (M.bd_homeo e) F.r).injective
  rw [map_zero,← pullH_comp_apply]
  rw [← pullH_comp_apply] at h
  exact h

theorem outside [AnRegular] [Poincare] [HBFinite]
    (hr : RichRestriction) (v : F.Vanish)
    (u : cohom ℚ (G.Y a) F.r)
    (h : pullH ℚ (M.j.an x) F.r (pullH ℚ (M.point e) F.r u) = 0)
    (w : cohom ℚ G.total F.r) (eq : u = pullH ℚ (subVal (G.Y a)) F.r w) :
    u = 0 := by
  let z := station M e
  let B := G.hostBC (RingHom.id ℂ)
  obtain ⟨d,-⟩ := z.dials B hr v
  obtain ⟨c,hc⟩ := (exact_πH_pullH ℚ (subVal (G.outer a)) F.r u).mp (boundary_zero M e u h)
  rw [← hc]
  exact (d.send_zero z.regular (z.rich B hr) c).mp
    ((exact_pullH_δH ℚ (subVal (G.Y a)) F.up _).mpr ⟨w,eq.symm.trans hc.symm⟩)

end AbsoluteHodge.Bridge.Disk.Projection
