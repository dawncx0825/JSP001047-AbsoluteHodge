module
public import Bridge.OrbitRealTop
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise

/-! Two copies of a test cycle with the same ambient homotopy class.
A class distinguishing them in the selected member gives a nonzero
arithmetic test on the complementary part. -/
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
    {Y Z : SchFT H.A} (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    (i j : Z ⟶ Y)
    (hom : ((subVal (G.Y (g t))).comp (endpoint M b e c i)).Homotopic
      ((subVal (G.Y (g t))).comp (endpoint M b e c j)))
    (a : cohom ℚ (G.Y (g t)) F.r)
    (diff : pullH ℚ (endpoint M b e c i) F.r a ≠ pullH ℚ (endpoint M b e c j) F.r a)
    (dec : ∃ v w, a = vanishing M.slice b m f e v + pullH ℚ (subVal (G.Y (g t))) F.r w)

include hom diff dec in
theorem detects :
    ∃ (r : Z ⟶ Y) (v : I → ℚ), pullB (H.seat (H.loc H.zero)) ℚ F.r (singleMap r)
      (atGate m (Along.singleCart c) H.zero (narrow f *ᵥ v)) ≠ 0 := by
  obtain ⟨v,w,rfl⟩ := dec
  by_contra! no
  apply diff
  rw [map_add,map_add,← pullH_comp_apply,← pullH_comp_apply,
    pullH_eq_of_homotopic ℚ hom,← endpoint_pullback,← endpoint_pullback,no,no]

end AbsoluteHodge.Bridge.Disk.Projection
