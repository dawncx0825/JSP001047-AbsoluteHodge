module
public import Bridge.OrbitRealProjective

/-! Three algebraic cycles on a chosen smooth fiber suffice to
generate the dual system tensored with the top comparison line.
The first two agree up to ambient homotopy; the third meets the first
transversely and misses the second. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    {Y Z : SchFT H.A} [Smooth Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    {W P : SchFT H.A} [Smooth W.π] [Smooth P.π]
    [Nonempty (P.pt (H.seat (H.loc H.zero)))]

include hm hf vert in
theorem generates_algebraic (hr : RichRestriction)
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (G.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    (i j : Z ⟶ Y)
    (k : W ⟶ Y) (u : P ⟶ Z) (v : P ⟶ W)
    [IsClosedImmersion i.hom] [IsClosedImmersion k.hom] [IsClosedImmersion u.hom]
    (pb : IsPullback u v i k) (miss : Disjoint (Set.range j.hom) (Set.range k.hom))
    (dw : ∀ x, W.π.rdim x = d) (dp : ∀ x, P.π.rdim x = 0)
    (hom : ((subVal (G.Y (g t))).comp (endpoint M b e c i)).Homotopic
      ((subVal (G.Y (g t))).comp (endpoint M b e c j))) :
    ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  have : IsProjective Y.π := projective (M.slice.baseChange c) (Sp.map (algebraMap ℚ H.A))
  have : IsProjective Z.π := by rw [← i.over]; exact IsProjective.comp_isClosedImmersion ..
  have : IsProper Z.π := IsProjective.isProper _
  obtain ⟨x,hx⟩ := three M b e c r i j k u v pb miss dim dw dp
  exact generates_special M b m hm f hf e vert c (sliced M.slice)
    (sliced (M.slice.baseChange c)) admissible hr sharp cap h orth r dim i j hom x hx

end AbsoluteHodge.Bridge.Disk.Projection
