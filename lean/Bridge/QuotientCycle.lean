module
public import Bridge.QuotientSharp
public import Bridge.QuotientTest
public import Bridge.OrbitRealTwoCopies
/-! Descend a difference of homologous ambient restrictions to the quotient. -/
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
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    (u : (R.tensor (HodgeSystem.tate p C.W q)).Map V) (hu : u.Epi)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    {Y Z : SchFT H.A} [Smooth Z.π] [IsProper Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    (hx : Compatible (single M.main)) (hy : Compatible (single Y)) (hz : Compatible (single Z))

include hx hy hz hm hu vert in
theorem generates_quotient
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (ambient : ∀ v, u.β *ᵥ v = 0 ↔ ∃ w, pullH ℚ (subVal (G.Y (g t))) F.r w =
      vanishing M.slice b m (.id (R.tensor (HodgeSystem.tate p C.W q))) e v)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    (i j : Z ⟶ Y)
    (hom : ∀ w, pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c i)) F.r w =
      pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c j)) F.r w)
    (x : cohom ℚ (G.Y (g t)) F.r)
    (diff : pullH ℚ (endpoint M b e c i) F.r x ≠ pullH ℚ (endpoint M b e c j) F.r x) :
    Nonempty I ∧ ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  let f := HodgeSystem.Map.id (R.tensor (HodgeSystem.tate p C.W q))
  have hi : IrredAtHome C V.toArithmeticSystem := by
    apply irred_quotient (tame M.slice b) m hm.toDefinesArithmeticTransport u hu e vert h
      (γ := γ) _ cap ambient
    rwa [F.up]
  obtain ⟨k,T,hk,hl,hu',hv⟩ := top_rail p r dim hz
  obtain ⟨a,ha⟩ := gate_restriction m k (Along.singleCart c) (singleMap i) hx hy hz hm hk
    (Along.isCart_singleCart c)
  obtain ⟨a',ha'⟩ := gate_restriction m k (Along.singleCart c) (singleMap j) hx hy hz hm hk
    (Along.isCart_singleCart c)
  have eq (v) : a.β *ᵥ (narrow f *ᵥ v) = a'.β *ᵥ (narrow f *ᵥ v) ↔
      pullH ℚ (endpoint M b e c i) F.r (vanishing M.slice b m f e v) =
      pullH ℚ (endpoint M b e c j) F.r (vanishing M.slice b m f e v) := by
    rw [← endpoint_pullback,← endpoint_pullback,ha,ha',(singleB _ _ _ _).injective.eq_iff,
      (k.b H.zero).equivFun.symm.injective.eq_iff]
  have hit : ∃ v, a.β *ᵥ (narrow f *ᵥ v) ≠ a'.β *ᵥ (narrow f *ᵥ v) := by
    obtain ⟨z,hz⟩ := ((tame M.slice b).decode_bijective (tame_homeo M.slice b t) m e).surjective x
    let v : J × Unit → ℚ := fun j => z j.1
    have nv : narrow f *ᵥ v = z := by
      funext j
      change ((1 : Matrix (J × Unit) (J × Unit) ℚ) *ᵥ v) (j,()) = _
      rw [one_mulVec]
    refine ⟨v,fun he => diff ?_⟩
    have ve : vanishing M.slice b m f e v = x := by
      simp only [vanishing,readout,LinearMap.comp_apply,mulVecLin_apply,nv,hz]
    rw [← ve]
    exact (eq v).mp he
  have kills (v) (hv : u.β *ᵥ v = 0) : a.β *ᵥ (narrow f *ᵥ v) = a'.β *ᵥ (narrow f *ᵥ v) := by
    apply (eq v).mpr
    obtain ⟨w,hw⟩ := (ambient v).mp hv
    change _ = vanishing M.slice b m f e v at hw
    rw [← hw,← pullH_comp_apply,← pullH_comp_apply,hom]
  refine ⟨?_,k,T,hk,hl,hu',hv,generates_difference u hu h hi a a' kills hit⟩
  by_contra! hI
  obtain ⟨v,hv⟩ := hit
  exact hv (kills _ (Subsingleton.elim ..))

end AbsoluteHodge.Bridge.Disk.Projection
