module
public import Bridge.OrbitRealDecompose

/-! Geometric criterion for a generating integral arithmetic Hodge
section. Compare two homotopic ambient copies of a smooth proper cycle
at one prescribed fiber. Only their pullbacks in that fiber must differ. -/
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
    {Y Z : SchFT H.A} [Smooth Z.π] [IsProper Z.π]
    [ConnectedSpace (Z.pt (H.seat (H.loc H.zero)))]
    (c : SFT.Cart (Sp.map C.gate.ψ) Y M.main)
    (hx : Compatible (single M.main)) (hy : Compatible (single Y)) (hz : Compatible (single Z))

include hx hy hz hm hf vert in
theorem generates_special (hr : RichRestriction)
    {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (h : V.IntegralVariation 0)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (G.Y (g t))) F.r w)
      (vanishing M.slice b m f e v) = 0)
    {d : ℕ} (r : (F.r:ℤ) = 2*(d:ℤ)) (dim : ∀ x, Z.π.rdim x = d)
    (i j : Z ⟶ Y)
    (hom : ((subVal (G.Y (g t))).comp (endpoint M b e c i)).Homotopic
      ((subVal (G.Y (g t))).comp (endpoint M b e c j)))
    (x : cohom ℚ (G.Y (g t)) F.r)
    (diff : pullH ℚ (endpoint M b e c i) F.r x ≠ pullH ℚ (endpoint M b e c j) F.r x) :
    ∃ (k : Marking H Unit (single Z) F.r) (T : HodgeSystem p H Unit),
      k.DefinesRail T ∧ k.Lattice ∧ T.Integral ∧ T.BettiIntegral ∧
      C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C))) := by
  have ht := hm.toDefinesArithmeticTransport
  obtain ⟨a,v,hit⟩ := detects M b m f e c i j hom x diff
    (decompose M b m ht f hf e vert hr sharp cap orth x)
  have rr := (station M (b t)).rich (G.hostBC (RingHom.id ℂ)) hr
  have hi := irred_orthogonal M.slice b m ht f hf e vert rr h sharp cap orth
  obtain ⟨k,T,hk,hl,hu,hv⟩ := top_rail p r dim hz
  exact ⟨k,T,hk,hl,hu,hv, generates_cycle f m k (Along.singleCart c)
    (singleMap a) hx hy hz hm hk (Along.isCart_singleCart c) h hi H.zero v hit⟩

end AbsoluteHodge.Bridge.Disk.Projection
