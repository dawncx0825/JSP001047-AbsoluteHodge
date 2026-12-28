module
public import Bridge.OrbitRealExhaust

/-! Supply the invariant perfect pairing from an algebraic station,
using the top class restricted from the ambient, in both parities. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M Betti

variable {F : Farm} {G : TameFamily F} {a : G.good}
    {K : Cube (Fin F.n) ⥤ SchFT ℂ}
    (z : TameFamily.Station (G := G) (RingHom.id ℂ) K a)
    [AnRegular] [Poincare] [Module.Finite ℚ (cohom ℚ (G.Y a) F.r)]

include z in
theorem exhaust_fiber (hr : RichRestriction)
    {J : Type} (r : J → Path a a)
    (sharp : SharpVariation (fun k => G.packet.tr ℚ F.d (.mk (r k))))
    (L : Submodule ℚ (cohom ℚ (G.Y a) F.r))
    (closed : ∀ k x, x ∈ L → pullH ℚ (G.packet.route (r k)) F.r x ∈ L)
    (amb : LinearMap.ker (G.δ ℚ a) ≤ L)
    (live : ∃ x ∈ L, G.δ ℚ a x ≠ 0) : L = ⊤ := by
  let b := G.hostBC (RingHom.id ℂ)
  obtain ⟨θ,hθ⟩ := z.nonzero b hr
  let e := LinearEquiv.ofBijective _ (z.bij_scale ℚ θ hθ)
  let T (k : J) := LinearEquiv.ofBijective _ (G.packet.bijective_pullH_route ℚ F.r (r k))
  let B : cohom ℚ (G.Y a) F.r →ₗ[ℚ] cohom ℚ (G.Y a) F.r →ₗ[ℚ] ℚ :=
    (cupH F.middle).compr₂ e.symm.toLinearMap
  have nz (x y) (h : B x y = 0) : cupH F.middle x y = 0 :=
    e.symm.injective (h.trans (map_zero _).symm)
  refine exhaust (G.δ ℚ a) L T _ ?_ closed amb live sharp B ?_ ?_ ?_
  · exact fun k x => (G.packet.tr_δ ℚ F.d (r k) F.up x).symm
  · intro k x y
    change e.symm (cupH F.middle (pullH ℚ (G.packet.route (r k)) F.r x)
      (pullH ℚ (G.packet.route (r k)) F.r y)) = e.symm (cupH F.middle x y)
    rw [← pullH_cupH]
    obtain ⟨u,hu⟩ := e.surjective (cupH F.middle x y)
    rw [← hu]
    exact congrArg e.symm (G.route_scale (r k) θ u)
  · exact fun y h => z.nonsingular ℚ y fun x => nz x y (h x)
  · exact fun y hy h => z.rich b hr y hy fun x hx => nz x y (h x hx)

end AbsoluteHodge.Bridge.Disk.Projection
