module
public import Bridge.QuotientReal
public import Bridge.OrbitRealLevels

/-! Geometric generation via the quotient by the full ambient image. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix Limits
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    {J : Type} [Resolution]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    {Y Z : SchFT H.A} [Smooth Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    {W P : SchFT H.A} [Smooth W.π] [Smooth P.π]
    [Nonempty (P.pt (H.seat (H.loc H.zero)))]

include b hm e vert in
theorem quotient_product
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : (R.tensor (HodgeSystem.tate p C.W q)).IntegralVariation 0)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    (i j : Z ⟶ Y)
    (k : W ⟶ Y) (u : P ⟶ Z) (v : P ⟶ W)
    {X : SchFT H.A} {B : Scheme.{0}}
    (D : Y ⟶ X) (L : Y.X ⟶ B) (merge : X.X ⨯ B ⟶ F.X.X)
    (eq : (M.slice.baseChange c).p = prod.lift D.hom L ≫ merge)
    [IsClosedImmersion (i ≫ D).hom] [IsClosedImmersion (k ≫ D).hom]
    (pb : IsPullback u v (i ≫ D) (k ≫ D))
    (idj : i ≫ D = j ≫ D)
    {s s' : Sp H.A ⟶ B} (hi : i.hom ≫ L = Z.π ≫ s)
    (hj : j.hom ≫ L = Z.π ≫ s') (hk : k.hom ≫ L = W.π ≫ s)
    (miss : Disjoint (Set.range s') (Set.range s))
    (path : Joined (s.pt (H.seat (H.loc H.zero))) (s'.pt (H.seat (H.loc H.zero))))
    (dw : ∀ x, W.π.rdim x = d) (dp : ∀ x, P.π.rdim x = 0)
    (surj : Function.Surjective (pullH ℚ (G.p.an ratCx) F.r)) :
    ∃ n : ℕ, ∃ V : HodgeSystem p C.W (Fin n),
      V.IntegralVariation 0 ∧ Nonempty (Fin n) ∧ ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  let A := M.slice.baseChange c
  have : IsProjective Y.π := projective A (Sp.map (algebraMap ℚ H.A))
  have : IsProper Y.π := IsProjective.isProper _
  have : IsSeparated D.hom := @IsSeparated.of_comp _ _ _ _ X.π (by rw [D.over]; infer_instance)
  have : IsClosedImmersion i.hom :=
    @IsClosedImmersion.of_comp _ _ _ _ D.hom (inferInstanceAs (IsClosedImmersion (i ≫ D).hom)) _
  have : IsClosedImmersion k.hom :=
    @IsClosedImmersion.of_comp _ _ _ _ D.hom (inferInstanceAs (IsClosedImmersion (k ≫ D).hom)) _
  have : IsClosedImmersion u.hom := MorphismProperty.of_isPullback (SFT.isPullback_hom pb).flip
    (inferInstanceAs (IsClosedImmersion (k ≫ D).hom))
  have : IsProjective Z.π := by rw [← i.over]; exact IsProjective.comp_isClosedImmersion ..
  have : IsProper Z.π := IsProjective.isProper _
  obtain ⟨x,hx⟩ := three M b e c r i j k u v (Ambient.same A D L merge eq hi hk pb)
    (Ambient.different L hj hk miss) dim dw dp
  refine quotient_from_cycles M b m hm e vert c (sliced M.slice) (sliced A) admissible
    sharp cap h r dim i j ?_ x hx
  intro w
  apply Ambient.equal_levels A D L merge eq hi hj idj _ _ path surj
  all_goals
    intro z
    unfold A; rw [TameFamily.Slice.baseChange_map,Scheme.pt.pt_comp]
    rfl

end AbsoluteHodge.Bridge.Disk.Projection
