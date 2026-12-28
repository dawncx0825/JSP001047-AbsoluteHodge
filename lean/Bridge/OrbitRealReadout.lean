module
public import Bridge.OrbitRealSummand
public import Bridge.OrbitRealSlice

/-! Apply the pencil criterion directly to a twisted summand of a
marked algebraic family. The required loop formula is a consequence. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Groups PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves

variable {H : Hall} {C : Cage H}
    {X B S : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace S]
    {P : VanPacket X B} {g : C(S,P.good)} {l : C(S,C.W.Pt)}
    {Y : SchFT C.W.A} (D : Projection P g l Y)
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {n q : ℤ} (m : Marking C.W J (Cell.single Y) n)
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q)))
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))

def readout : (I → ℚ) →ₗ[ℚ] cohom ℚ (P.Y (g t)) n :=
  (D.decode m e).comp (narrow f).mulVecLin

include hm vert in
theorem realize (r : Path t t) :
    ∃ b, C.Orbit V.toArithmeticSystem C.W.zero b ∧
      ∀ v, readout D m f e (b.val *ᵥ v) =
        pullH ℚ (P.route (r.map g.continuous)) n (readout D m f e v) := by
  obtain ⟨z,d,u,hu,eq⟩ := D.loop m hm e r
  refine ⟨V.shift z C.W.zero d,Cage.orbit_iff_mark.mpr ⟨z,d,u,rfl,?_⟩,?_⟩
  · intro i
    rw [hu,e]
    exact vert _
  intro v
  simp only [readout,LinearMap.comp_apply,mulVecLin_apply]
  rw [mulVec_mulVec,← commutes_narrow,← mulVec_mulVec,eq]

include hm vert in
theorem irred [PathConnectedSpace S] (h : V.IntegralVariation 0)
    {a : P.good} {K : Type} {γ : K → πpath a a}
    (sharp : SharpVariation (P.tr ℚ (n+1) ∘ γ)) (cap : Captures g γ)
    (outside : ∀ v w, readout D m f e v = pullH ℚ (subVal (P.Y (g t))) n w → v = 0) :
    IrredAtHome C V.toArithmeticSystem :=
  irred_slice P g t h sharp cap _ outside (realize D m hm f e vert)

end AbsoluteHodge.Bridge.Disk.Projection
