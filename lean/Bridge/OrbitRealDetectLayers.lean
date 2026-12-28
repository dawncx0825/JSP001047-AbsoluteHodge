module
public import Bridge.OrbitRealDetectSeed
public import Bridge.QuotientSeed
public import Bridge.OrbitRealApplication
public import Bridge.OrbitRealTwoLevels

/-! Refinement of QuotientLayers, retaining the quotient, cycle maps and restriction formulas. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1350000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Matrix Limits
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} {α : F.X.X ≅ X.X ⨯ B}
    {d : ℕ} {a a' : Sp ℚ ⟶ B} (O : Tests α a a' d)

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [Analytic.Connectivity] [AnalyticMoves]
    {g : C(S,O.D.family.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : O.D.family.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {J : Type} [Resolution]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
open Projection in
include b hm e vert in
theorem detector (wl : WeakLefschetz.Boundary)
    {x : O.D.family.good} {N : Type} {γ : N → πpath x x}
    (sharp : SharpVariation (O.D.family.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : (R.tensor (HodgeSystem.tate p C.W q)).IntegralVariation 0)
    (r : F.r = 2*d)
    {χ : Sp C.W.A ⟶ Cultivation.P O.σ}
    (frame : IsPullback M.slice.map M.main.π O.A.f χ)
    (E : Sp H.A ⟶ Sp ℚ) (zero : Sp.map C.gate.ψ ≫ χ = E ≫ O.D.zero)
    (miss : Disjoint (Set.range a') (Set.range a)) (path : Joined (a.pt ratCx) (a'.pt ratCx)) :
    Nonempty (Detector M b m e (O.L.Z.baseChange E) R q) := by
  have sz : Smooth (O.L.Z.baseChange E).π :=
    MorphismProperty.of_isPullback (O.L.Z.cart E).pb O.L.smZ
  have sw : Smooth (O.L.W.baseChange E).π :=
    MorphismProperty.of_isPullback (O.L.W.cart E).pb O.L.smW
  have sp : Smooth (O.L.P.baseChange E).π :=
    MorphismProperty.of_isPullback (O.L.P.cart E).pb O.L.smP
  have := O.L.smZ
  have := O.L.smW
  have := O.L.smP
  have : IsClosedImmersion (O.L.z.baseChange E).hom :=
    MorphismProperty.of_isPullback (SFT.comm_baseChange _ E).pb O.L.clZ
  have : IsClosedImmersion (O.L.w.baseChange E).hom :=
    MorphismProperty.of_isPullback (SFT.comm_baseChange _ E).pb O.L.clW
  let x := H.seat (H.loc H.zero)
  have et : E.pt x = ratCx := Subsingleton.elim ..
  have := O.L.conn
  have : ConnectedSpace ((O.L.Z.baseChange E).pt x) :=
    ((O.L.Z.cart E).pb.anHomeomorph et).connectedSpace_iff.mpr inferInstance
  have : Nonempty ((O.L.P.baseChange E).pt x) :=
    O.L.meet.map ((O.L.P.cart E).pb.anHomeomorph et).symm
  refine detector_seed O.D M b m hm e vert wl sharp cap h
    (d := d) (by omega) ?_ frame E zero α (O.L.z.baseChange E) (O.L.w.baseChange E)
    (O.L.u.baseChange E) (O.L.v.baseChange E) (SFT.isPullback_baseChange O.L.pb E)
    (after E O.L.z _ O.first) (after E O.L.z _ O.other) (after E O.L.w _ O.last)
    ?_ ?_ ?_ ?_
  · intro z;rw [Scheme.Hom.rdim_baseChange (O.L.Z.cart E).pb,O.L.dz]
  · apply Disjoint.mono _ _ miss
    · rintro _ ⟨v,rfl⟩;exact ⟨E v,rfl⟩
    · rintro _ ⟨v,rfl⟩;exact ⟨E v,rfl⟩
  · rw [Scheme.pt.pt_comp,Scheme.pt.pt_comp,show E.pt _ = ratCx from et];exact path
  · intro w;rw [Scheme.Hom.rdim_baseChange (O.L.W.cart E).pb,O.L.dw]
  · intro z;rw [Scheme.Hom.rdim_baseChange (O.L.P.cart E).pb,O.L.dp]

end AbsoluteHodge.Bridge.Disk.Layers
