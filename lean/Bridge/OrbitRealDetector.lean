module
public import Bridge.QuotientCycle

/-! Keep the difference of the two rational cycle restrictions, its
descent to the primitive quotient, and the identity on marked
coordinates. The descent argument refines generates_difference. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Groups MumfordTate.M Betti Cell Curves
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {H : Hall} {C : Cage H} {p : ℕ} [Fact p.Prime]
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : ℤ} {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J} {T : HodgeSystem p H Unit}

theorem descend_difference (u : (R.tensor (HodgeSystem.tate p C.W q)).Map V)
    (hu : u.Epi) (a b : (R.pull C.gate).Map T)
    (kills : ∀ v, u.β *ᵥ v = 0 → a.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v) =
        b.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v))
    (hit : ∃ v, a.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v) ≠
        b.β *ᵥ (narrow (.id (R.tensor (HodgeSystem.tate p C.W q))) *ᵥ v)) :
    ∃ δ : (V.pull C.gate).Map (T.tensor ((HodgeSystem.tate p C.W q).pull C.gate)),
      δ.β ≠ 0 ∧ δ.β * u.β =
        (twisted_test (.id (R.tensor (HodgeSystem.tate p C.W q))) (a + -b)).β := by
  let f := HodgeSystem.Map.id (R.tensor (HodgeSystem.tate p C.W q))
  let d := twisted_test f (a + -b)
  have eq (v) : d.β *ᵥ v = 0 ↔ a.β *ᵥ (narrow f *ᵥ v) = b.β *ᵥ (narrow f *ᵥ v) := by
    have z (j : Unit) : (d.β *ᵥ v) (j,()) =
        ((a.β *ᵥ (narrow f *ᵥ v)) - (b.β *ᵥ (narrow f *ᵥ v))) j := by
      rw [twisted_test_apply,HodgeSystem.Map.add_β,HodgeSystem.Map.neg_β,add_mulVec,neg_mulVec,
        sub_eq_add_neg]
    rw [← sub_eq_zero (a := a.β *ᵥ (narrow f *ᵥ v))]
    constructor
    · intro hv; funext j; rw [← z,hv]; rfl
    · intro hv; funext ⟨j,⟨⟩⟩; rw [z,hv]; rfl
  have sub : u.β.mulVecLin.ker ≤ d.β.mulVecLin.ker := fun v hv => (eq v).mpr (kills v hv)
  obtain ⟨A,e⟩ := mat_ker_desc hu sub
  obtain ⟨g,rfl⟩ := (u.pull C.gate).desc_epi hu d A e
  refine ⟨g,?_,e⟩
  obtain ⟨v,hv⟩ := hit
  intro zero
  apply hv
  apply (eq v).mp
  rw [← e,zero,Matrix.zero_mul,zero_mulVec]

variable {S : Type} [TopologicalSpace S] {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,C.W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT C.W.A}
    (M : G.Frame K) (b : ∀ s, M.g (C.W.seat (l s)) = g s)
    (m : Marking C.W J (single M.main) F.r)
    {t : S} (e : C.W.loc C.W.zero = l t)

structure Detector (Z : SchFT H.A) (R : HodgeSystem p C.W J) (q : ℤ) where
  n : ℕ
  V : HodgeSystem p C.W (Fin n)
  [nonzero : Nonempty (Fin n)]
  variation : V.IntegralVariation 0
  u : (R.tensor (HodgeSystem.tate p C.W q)).Map V
  epi : u.Epi
  ker (v) : u.β *ᵥ v = 0 ↔ ∃ w, pullH ℚ (subVal (G.Y (g t))) F.r w =
      vanishing M.slice b m (.id (R.tensor (HodgeSystem.tate p C.W q))) e v
  irred : IrredAtHome C V.toArithmeticSystem
  k : Marking H Unit (single Z) F.r
  T : HodgeSystem p H Unit
  top : k.DefinesRail T
  lattice : k.Lattice
  integral : T.Integral
  betti : T.BettiIntegral
  Y : SchFT H.A
  c : SFT.Cart (Sp.map C.gate.ψ) Y M.main
  i : Z ⟶ Y
  j : Z ⟶ Y
  left : (R.pull C.gate).Map T
  right : (R.pull C.gate).Map T
  left_eq (s v) : Cell.pullB (H.seat (H.loc s)) ℚ F.r (singleMap i)
      (atGate m (Along.singleCart c) s v) = (k.b s).equivFun.symm (left.β *ᵥ v)
  right_eq (s v) : Cell.pullB (H.seat (H.loc s)) ℚ F.r (singleMap j)
      (atGate m (Along.singleCart c) s v) = (k.b s).equivFun.symm (right.β *ᵥ v)
  δ : (V.pull C.gate).Map (T.tensor ((HodgeSystem.tate p C.W q).pull C.gate))
  nontrivial : δ.β ≠ 0
  desc : δ.β * u.β =
    (twisted_test (.id (R.tensor (HodgeSystem.tate p C.W q))) (left + -right)).β
  generates : C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p H q)).pull (down C)))

end AbsoluteHodge.Bridge.Disk.Projection
