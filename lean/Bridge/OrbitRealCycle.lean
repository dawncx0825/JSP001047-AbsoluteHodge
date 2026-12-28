module
public import Bridge.OrbitRealRestrictionMap

/-! The top restriction to one cycle supplies the arithmetic section.
Only the restriction on rational cohomology at a single point is
tested. In particular no trace isomorphism with a Tate object is used. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory Matrix
open scoped Kronecker
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Projection

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {I J L : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
    {V : HodgeSystem p C.W I} {R : HodgeSystem p C.W J} {T : HodgeSystem p W L}
    {q : ℤ} (f : V.Map (R.tensor (HodgeSystem.tate p C.W q)))

def twisted_test (a : (R.pull C.gate).Map T) :
    (V.pull C.gate).Map (T.tensor ((HodgeSystem.tate p C.W q).pull C.gate)) :=
  (a.tensor (.id _)).comp (f.pull C.gate)

theorem twisted_test_apply (a : (R.pull C.gate).Map T) (v : I → ℚ) (j : L) :
    ((twisted_test f a).β *ᵥ v) (j,()) = (a.β *ᵥ (narrow f *ᵥ v)) j := by
  change (((a.β ⊗ₖ (1 : Matrix Unit Unit ℚ)) * f.β) *ᵥ v) (j,()) = _
  rw [← mulVec_mulVec]
  simp [narrow,mulVec,dotProduct,Fintype.sum_prod_type]

variable {X : Cell (SchFT C.W.A)} {Y Z : Cell (SchFT W.A)}
    {n : ℤ} (m : Marking C.W J X n) (k : Marking W L Z n)
    (u : Cell.Along Y X (Sp.map C.gate.ψ)) (i : Z ⟶ Y)
    [BettiMarkingLaws] [MarkedGeneratorLaws]
    (hx : Compatible X) (hy : Compatible Y) (hz : Compatible Z)
    (hm : m.DefinesRail R) (hk : k.DefinesRail T) (hu : u.IsCart)

include hx hy hz hm hk hu in
theorem test_nonzero (s : W.Mark) (v : I → ℚ)
    (hit : Cell.pullB (W.seat (W.loc s)) ℚ n i (atGate m u s (narrow f *ᵥ v)) ≠ 0) :
    ∃ a : (R.pull C.gate).Map T, (twisted_test f a).β ≠ 0 := by
  obtain ⟨a,ha⟩ := gate_restriction m k u i hx hy hz hm hk hu
  refine ⟨a,fun e => hit ?_⟩
  rw [ha]
  have z : a.β *ᵥ (narrow f *ᵥ v) = 0 := by
    funext j
    rw [← twisted_test_apply,e,zero_mulVec]; rfl
  rw [z,map_zero]

include hx hy hz hm hk hu in
theorem generates_cycle [Unique L] (h : V.IntegralVariation 0)
    (hi : IrredAtHome C V.toArithmeticSystem) (s : W.Mark) (v : I → ℚ)
    (hit : Cell.pullB (W.seat (W.loc s)) ℚ n i (atGate m u s (narrow f *ᵥ v)) ≠ 0) :
    C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p W q)).pull (down C))) := by
  obtain ⟨a,ha⟩ := test_nonzero f m k u i hx hy hz hm hk hu s v hit
  let : Unique (L × Unit) := ⟨⟨(default,())⟩,fun _ => Subsingleton.elim ..⟩
  simpa only [HodgeSystem.tate,HodgeSystem.pull_powers] using
    generates_endpoint h hi (twisted_test f a) ha

end AbsoluteHodge.Bridge.Disk
