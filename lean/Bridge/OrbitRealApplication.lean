module
public import Bridge.OrbitRealTwoLevels

/-! Transport the three rational cycles to the arithmetic base and
apply the generating theorem at the marked endpoint. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1350000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Matrix Limits
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} {α : F.X.X ≅ X.X ⨯ B}
    {d : ℕ} {a a' : Sp ℚ ⟶ B} (O : Tests α a a' d)

theorem after {V : Scheme.{0}} (E : V ⟶ Sp ℚ) {Z : SchFT ℚ}
    (z : Z ⟶ X) {u : Sp ℚ ⟶ B} (g : F.X.X.Raw) (h : (z.hom ≫ panel α u).rawMap g = 0) :
    (horizontal α E (z.baseChange E) (E ≫ u)).rawMap g = 0 := by
  have e : horizontal α E (z.baseChange E) (E ≫ u) = (Z.cart E).hom ≫ z.hom ≫ panel α u := by
    rw [horizontal,panel,← Category.assoc z.hom,← Category.assoc (Z.cart E).hom,←
      Category.assoc (Z.cart E).hom,Category.assoc (Z.cart E).hom z.hom]
    simp only [prod.comp_lift,SFT.baseChange_cart,Category.comp_id,
      ← Category.assoc z.hom X.π,z.over,SFT.Cart.over_assoc]
  rw [e,Scheme.Hom.comp_rawMap,RingHom.comp_apply,h,map_zero]

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [Analytic.Connectivity] [AnalyticMoves]
    {g : C(S,O.D.family.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : O.D.family.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
open Projection in
include hm hf vert in
theorem generates (wl : WeakLefschetz.Boundary) (hr : RichRestriction)
    {x : O.D.family.good} {N : Type} {γ : N → πpath x x}
    (sharp : SharpVariation (O.D.family.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (O.D.family.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0)
    (r : F.r = 2*d)
    {χ : Sp C.W.A ⟶ Cultivation.P O.σ}
    (frame : IsPullback M.slice.map M.main.π O.A.f χ)
    (E : Sp H.A ⟶ Sp ℚ) (zero : Sp.map C.gate.ψ ≫ χ = E ≫ O.D.zero)
    (miss : Disjoint (Set.range a') (Set.range a)) (path : Joined (a.pt ratCx) (a'.pt ratCx)) :
    ∃ (Z : SchFT H.A) (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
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
  refine ⟨_,generates_seed O.D M b m hm f hf e vert wl hr sharp cap h orth
    (d := d) (by omega) ?_ frame E zero α (O.L.z.baseChange E) (O.L.w.baseChange E)
    (O.L.u.baseChange E) (O.L.v.baseChange E) (SFT.isPullback_baseChange O.L.pb E)
    (after E O.L.z _ O.first) (after E O.L.z _ O.other) (after E O.L.w _ O.last)
    ?_ ?_ ?_ ?_⟩
  · intro z;rw [Scheme.Hom.rdim_baseChange (O.L.Z.cart E).pb,O.L.dz]
  · apply Disjoint.mono _ _ miss
    · rintro _ ⟨v,rfl⟩;exact ⟨E v,rfl⟩
    · rintro _ ⟨v,rfl⟩;exact ⟨E v,rfl⟩
  · rw [Scheme.pt.pt_comp,Scheme.pt.pt_comp,show E.pt _ = ratCx from et];exact path
  · intro w;rw [Scheme.Hom.rdim_baseChange (O.L.W.cart E).pb,O.L.dw]
  · intro z;rw [Scheme.Hom.rdim_baseChange (O.L.P.cart E).pb,O.L.dp]

end AbsoluteHodge.Bridge.Disk.Layers
