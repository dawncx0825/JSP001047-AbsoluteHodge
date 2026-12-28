module
public import Bridge.OrbitRealBoundary

/-! The pencil criterion for a twisted subsystem in the kernel of the
restriction to the algebraic boundary. Only the matrix identity at the
distinguished Betti fiber is needed. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [HBFinite]

include b hm hf e vert in
theorem irred_frame (hr : RichRestriction) (hv : F.Vanish)
    (h : V.IntegralVariation 0)
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (res : ∀ v, pullB (C.W.seat (C.W.loc C.W.zero)) ℚ F.r (singleMap M.j)
      ((m.b C.W.zero).equivFun.symm (narrow f *ᵥ v)) = 0) :
    IrredAtHome C V.toArithmeticSystem := by
  apply irred (tame M.slice b) m hm f e vert h (γ := γ) _ cap
  · intro v w hw
    apply narrow_inj f hf
    rw [mulVec_zero]
    exact nonambient M b e m hr hv _ (res v) w hw
  · rwa [F.up]

end AbsoluteHodge.Bridge.Disk.Projection
