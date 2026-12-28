module
public import Bridge.OrbitRealSupply

/-! Values of the descended map are differences of the two genuine
cohomological restrictions, on every marked vector. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Projection.Detector
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H} {p : ℕ} [Fact p.Prime]
    {J : Type} [DecidableEq J] [Fintype J]
    {q : ℤ} {R : HodgeSystem p C.W J}
    {S : Type} [TopologicalSpace S] {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    {M : G.Frame K} {b : ∀ s, M.g (C.W.seat (l s)) = g s}
    {m : Marking C.W J (single M.main) F.r}
    {t : S} {e : C.W.loc C.W.zero = l t} {Z : SchFT H.A}
    (D : Detector M b m e Z R q)

theorem value (v : J × Unit → ℚ) :
    let f := HodgeSystem.Map.id (R.tensor (HodgeSystem.tate p C.W q))
    (fun i : Unit => (D.δ.β *ᵥ (D.u.β *ᵥ v)) (i,())) =
      (D.left.β *ᵥ (narrow f *ᵥ v)) - (D.right.β *ᵥ (narrow f *ᵥ v)) := by
  funext i
  rw [mulVec_mulVec,D.desc,twisted_test_apply,HodgeSystem.Map.add_β,HodgeSystem.Map.neg_β,
    add_mulVec,neg_mulVec,sub_eq_add_neg]

theorem pullback (v : J × Unit → ℚ) :
    let x := vanishing M.slice b m (.id (R.tensor (HodgeSystem.tate p C.W q))) e v
    singleB (H.seat (H.loc H.zero)) ℚ F.r Z ((D.k.b H.zero).equivFun.symm
      (fun i : Unit => (D.δ.β *ᵥ (D.u.β *ᵥ v)) (i,()))) =
      pullH ℚ (endpoint M b e D.c D.i) F.r x - pullH ℚ (endpoint M b e D.c D.j) F.r x := by
  dsimp only
  rw [← endpoint_pullback,← endpoint_pullback,D.left_eq,D.right_eq,D.value,map_sub,map_sub]

theorem ker_delta (v : J × Unit → ℚ) :
    D.u.β *ᵥ v = 0 ↔ G.δ ℚ (g t)
      (vanishing M.slice b m (.id (R.tensor (HodgeSystem.tate p C.W q))) e v) = 0 := by
  rw [D.ker]
  exact (exact_pullH_δH ℚ _ F.up _).symm

end AbsoluteHodge.Bridge.Disk.Projection.Detector
