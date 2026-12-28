module
public import Bridge.OrbitRealLevels

/-! A criterion on a single fiber in a projective product. Upstairs it
suffices to contain the specified copies of the two downstairs cycles.
The transversality and finite intersection are tested downstairs. -/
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
theorem generates_product (hr : RichRestriction)
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (G.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0)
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
    ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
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
  have ht := hm.toDefinesArithmeticTransport
  obtain ⟨v,w,rfl⟩ := decompose M b m ht f hf e vert hr sharp cap orth x
  have ew : pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c i)) F.r w =
      pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c j)) F.r w := by
    apply Ambient.equal_levels A D L merge eq hi hj idj _ _ path surj
    all_goals
      intro z
      unfold A; rw [TameFamily.Slice.baseChange_map,Scheme.pt.pt_comp]
      rfl
  have hit : ∃ a : Z ⟶ Y, pullB (H.seat (H.loc H.zero)) ℚ F.r (singleMap a)
      (atGate m (Along.singleCart c) H.zero (narrow f *ᵥ v)) ≠ 0 := by
    by_contra! no
    apply hx
    rw [map_add,map_add,← pullH_comp_apply,← pullH_comp_apply,ew,
      ← endpoint_pullback,← endpoint_pullback,no,no]
  obtain ⟨a,ha⟩ := hit
  have rr := (station M (b t)).rich (G.hostBC (RingHom.id ℂ)) hr
  have ir := irred_orthogonal M.slice b m ht f hf e vert rr h sharp cap orth
  obtain ⟨k,T,hkt,hl,hu,hv⟩ := top_rail p r dim (admissible (H := H))
  exact ⟨k,T,hkt,hl,hu,hv, generates_cycle f m k (Along.singleCart c)
    (singleMap a) (sliced M.slice) (sliced A) admissible hm hkt
    (Along.isCart_singleCart c) h ir H.zero v ha⟩

end AbsoluteHodge.Bridge.Disk.Projection
