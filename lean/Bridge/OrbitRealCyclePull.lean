module
public import Bridge.OrbitRealCycle
public import Bridge.OrbitRealOrthogonal

/-! The endpoint test can be made directly on the complex subvariety
of a prescribed member of the measuring pencil. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q)))
    {t : S} (e : C.W.loc C.W.zero = l t)
    {Y Z : SchFT H.A}
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main) (i : Z ⟶ Y)

def endpoint : C(Z.pt (H.seat (H.loc H.zero)), G.Y (g t)) :=
  let e' := (congrArg C.W.loc C.gate_zero).trans e
  (M.point ((congrArg (fun z => M.g (C.W.seat z)) e').trans (b t))).comp
    ((c.an (C.gate.seatOfEq (C.gate.loc_lift H.zero).symm)).comp
      (i.an (H.seat (H.loc H.zero))))

theorem endpoint_value (x : C.W.Mark) (hx : x = C.W.zero) (v : I → ℚ) :
    pullH ℚ (M.point ((congrArg (fun z => M.g (C.W.seat z))
      ((congrArg C.W.loc hx).trans e)).trans (b t))) F.r
      (vanishing M.slice b m f e v) =
    singleB (C.W.seat (C.W.loc x)) ℚ F.r _ ((m.b x).equivFun.symm (narrow f *ᵥ v)) := by
  subst x
  exact point_decode M b e m _

theorem endpoint_pullback (v : I → ℚ) :
    singleB (H.seat (H.loc H.zero)) ℚ F.r _
      (pullB _ ℚ F.r (singleMap i)
        (atGate m (Along.singleCart c) H.zero (narrow f *ᵥ v))) =
      pullH ℚ (endpoint M b e c i) F.r (vanishing M.slice b m f e v) := by
  rw [singleB_pullB,atGate,Along.singleB_pullB_cart,endpoint,pullH_comp_apply,
    pullH_comp_apply,endpoint_value]
  exact C.gate_zero

end AbsoluteHodge.Bridge.Disk.Projection
