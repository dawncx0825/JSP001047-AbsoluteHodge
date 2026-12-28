module
public import Bridge.QuotientRail
/-! Produce an integral quotient directly from the cohomology of the slice. -/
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
    {J : Type} [Resolution]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single M.main) F.r)
    (hm : m.DefinesRail R)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    {Y Z : SchFT H.A} [Smooth Z.π] [IsProper Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    (hx : Compatible (single M.main)) (hy : Compatible (single Y)) (hz : Compatible (single Z))

include hx hy hz hm vert in
theorem quotient_from_cycles
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : (R.tensor (HodgeSystem.tate p C.W q)).IntegralVariation 0)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    (i j : Z ⟶ Y)
    (hom : ∀ w, pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c i)) F.r w =
      pullH ℚ ((subVal (G.Y (g t))).comp (endpoint M b e c j)) F.r w)
    (x : cohom ℚ (G.Y (g t)) F.r)
    (diff : pullH ℚ (endpoint M b e c i) F.r x ≠ pullH ℚ (endpoint M b e c j) F.r x) :
    ∃ n : ℕ, ∃ V : HodgeSystem p C.W (Fin n),
      V.IntegralVariation 0 ∧ Nonempty (Fin n) ∧ ∃ (k : Marking H Unit (single Z) F.r)
        (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  obtain ⟨a,A,f,hf⟩ := ambient_rail M b e m hm
  obtain ⟨n,V,u,hu,hker,hV⟩ := integral_quotient (f.tensor (.id (HodgeSystem.tate p C.W q))) h
  refine ⟨n,V,hV,generates_quotient M b m hm u hu e vert c hx hy hz sharp cap hV ?_
    r dim i j hom x diff⟩
  intro v
  change v ∈ u.β.mulVecLin.ker ↔ _
  rw [hker,HodgeSystem.Map.tensor_β,HodgeSystem.Map.id_β,twist_image,hf]
  have nv : narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v = fun j => v (j,()) := by
    funext j
    change ((1 : Matrix (J × Unit) (J × Unit) ℚ) *ᵥ v) (j,()) = _
    rw [one_mulVec]
  simp only [vanishing,readout,LinearMap.comp_apply,mulVecLin_apply,nv]

end AbsoluteHodge.Bridge.Disk.Projection
