module
public import Bridge.OrbitRealPrimitive

/-! The primitive version of the monodromy criterion. Orthogonality to
ambient restrictions is enough, with no vanishing assumption on an open
subset of the projective ambient variety. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H}
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {Y : SchFT C.W.A}
    (A : G.Slice Y) (b : ∀ s, A.g (C.W.seat (l s)) = g s)
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J}
    {q : ℤ} (m : Marking C.W J (single Y) F.r)
    (hm : m.DefinesArithmeticTransport R.toArithmeticSystem)
    (f : V.Map (R.tensor (HodgeSystem.tate p C.W q))) (hf : f.Mono)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))

def vanishing (v : I → ℚ) : cohom ℚ (G.Y (g t)) F.r := (tame A b).readout m f e v

include hm hf vert in
theorem irred_orthogonal (hr : G.Rich ℚ (g t))
    (h : V.IntegralVariation 0) {a : G.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (G.packet.tr ℚ F.d ∘ γ)) (cap : Captures g γ)
    (orth : ∀ v w, cupH F.middle (pullH ℚ (subVal (G.Y (g t))) F.r w)
      (vanishing A b m f e v) = 0) :
    IrredAtHome C V.toArithmeticSystem := by
  apply irred (tame A b) m hm f e vert h (γ := γ) _ cap
  · intro v w hw
    apply (tame A b).readout_injective m f e (tame_homeo A b t) hf
    rw [map_zero]
    apply hr
    · exact (exact_pullH_δH ℚ _ F.up _).mpr ⟨w,hw.symm⟩
    · intro x hx
      obtain ⟨z,rfl⟩ := (exact_pullH_δH ℚ _ F.up x).mp hx
      exact orth v z
  · rwa [F.up]

end AbsoluteHodge.Bridge.Disk.Projection
