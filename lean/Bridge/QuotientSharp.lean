module
public import Bridge.OrbitRealReadout
/-! Monodromy on a quotient by all ambient restrictions. -/
@[expose] public noncomputable section
set_option maxHeartbeats 800000
namespace AbsoluteHodge.Bridge.Disk.Projection
open Path.Homotopic.Quotient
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
    (u : (R.tensor (HodgeSystem.tate p C.W q)).Map V) (hu : u.Epi)
    {t : S} (e : C.W.loc C.W.zero = l t)
    (vert : ∀ s, C.baseHom.pt (l s) = C.baseHom.pt (l t))

include hm vert hu in
theorem irred_quotient [PathConnectedSpace S] (h : V.IntegralVariation 0)
    {a : P.good} {N : Type} {γ : N → πpath a a}
    (sharp : SharpVariation (P.tr ℚ (n+1) ∘ γ)) (cap : Captures g γ)
    (ambient : ∀ v, u.β *ᵥ v = 0 ↔ ∃ w, pullH ℚ (subVal (P.Y (g t))) n w =
      D.readout m (.id (R.tensor (HodgeSystem.tate p C.W q))) e v) :
    IrredAtHome C V.toArithmeticSystem := by
  let U := R.tensor (HodgeSystem.tate p C.W q)
  let d : (J × Unit → ℚ) →ₗ[ℚ] P.E ℚ (n+1) (g t) :=
    (δH ℚ (subVal (P.Y (g t))) (show n+1=n+1 from rfl)).comp (D.readout m (.id U) e)
  have ker : ∀ v, d v = 0 ↔ u.β *ᵥ v = 0 :=
    fun v => (exact_pullH_δH ℚ _ (show n+1=n+1 from rfl) _).trans (ambient v).symm
  obtain ⟨s,hs⟩ := u.β.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  have sect (v) : u.β *ᵥ s v = v := DFunLike.congr_fun hs v
  let i := d.comp s
  have factor (v) : i (u.β *ᵥ v) = d v := by
    apply sub_eq_zero.mp
    change d _ - d _ = 0
    rw [← map_sub,ker,mulVec_sub,sect,sub_self]
  refine irred_of_sharp (captured_sharp P g t sharp cap) i ?_ ?_ h
  · intro v w hw
    have hz : d (s (v-w)) = 0 := by change i (v-w) = 0; rw [map_sub,hw,sub_self]
    simpa only [sect,sub_eq_zero] using (ker _).mp hz
  · intro x
    unfold πpath at x
    induction x with
    | mk r =>
      obtain ⟨z,hz,eq⟩ := D.realize m hm (.id U) e vert r
      obtain ⟨a,d',l',rfl,hv⟩ := Cage.orbit_iff_mark.mp hz
      refine ⟨V.shift a C.W.zero d',Cage.orbit_iff_mark.mpr ⟨a,d',l',rfl,hv⟩,?_⟩
      intro v
      obtain ⟨v,rfl⟩ := hu v
      rw [mulVec_mulVec,commutes u,← mulVec_mulVec,factor,factor]
      simp only [d,LinearMap.comp_apply,← mk_map,P.tr_δ]
      exact congrArg (δH ℚ _ (show n+1=n+1 from rfl)) (eq v)

end AbsoluteHodge.Bridge.Disk.Projection
