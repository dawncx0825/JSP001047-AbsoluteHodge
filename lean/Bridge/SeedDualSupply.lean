module
public import Bridge.SeedTopUnit
public import Bridge.PolarSource
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizationOperations

/-! The twisted generator produced by a top restriction suffices.
No assumption about untwisted arithmetic generators is made in that case. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
open Disk Disk.Shore AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2500000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Cage W} {T : C.TangentialMarking} {V : HodgeSystem 2 C.W J}

def DualSupply (C : Cage W) (V : HodgeSystem 2 C.W J) : Prop :=
  C.Generates V.dual ∨ ∃ R : HodgeSystem 2 W (Unit × Unit),
    Nonempty J ∧ (line W 0).SQ R ∧
    (V.dual.tensor (R.pull (down C))).IntegralVariation 0 ∧
    C.Generates (V.dual.tensor (R.pull (down C)))

theorem DualSupply.of_top [Nonempty J] (pol : V.IntegralVariation 0)
    (inj : Function.Injective W.a) {S : SchFT W.A} {d : ℕ}
    (hs : Smooth S.π) (hp : IsProjective S.π) (hd : ∀ x, S.π.rdim x = d)
    {k : Marking W Unit (Cell.single S) (2*(d:ℤ))} {R : HodgeSystem 2 W Unit}
    (h : k.DefinesRail R) (u : R.Integral) (b : R.BettiIntegral)
    (g : C.Generates (V.dual.tensor ((R.tensor (line W d)).pull (down C)))) :
    DualSupply C V :=
  .inr ⟨_,inferInstance,top_unit inj hs hp hd h,top_variation pol u b g,g⟩

theorem DualSupply.of_restriction [Nonempty J] (pol : V.IntegralVariation 0)
    (inj : Function.Injective W.a) {S : SchFT W.A} {d : ℕ}
    (hs : Smooth S.π) (hp : IsProjective S.π) (hd : ∀ x, S.π.rdim x = d)
    {k : Marking W Unit (Cell.single S) (2*(d:ℤ))} {R : HodgeSystem 2 W Unit}
    (h : k.DefinesRail R) (u : R.Integral) (b : R.BettiIntegral)
    (ir : IrredAtHome C V.toArithmeticSystem)
    (δ : (V.pull C.gate).Map (R.tensor ((line C.W d).pull C.gate))) (nz : δ.β ≠ 0) :
    DualSupply C V := by
  let : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim ..⟩
  revert nz δ
  rw [show (line C.W d).pull C.gate = line W d from HodgeSystem.pull_powers ..]
  exact fun f hf => DualSupply.of_top pol inj hs hp hd h u b (generates_endpoint pol ir f hf)

theorem DualSupply.seeded {X : HodgeSystem 2 W I} {A : HodgeSystem 2 W J}
    (gen : DualSupply C V) (aux : C.aux = 1) (big : C.large)
    (h : T.Tuning 0 V A) (u : X.dual.Hidden A (T.mon V.toArithmeticSystem)) : X.Seeded := by
  rcases gen with g|⟨R,ne,unit,pol,g⟩
  · have t : T.Block V.dual A.dual := ⟨aux,big,dual_tuning h,g⟩
    apply HodgeSystem.seeded_of_hidden t
    have sq := u.dual
    rw [HodgeSystem.dual_twice] at sq
    rw [HodgeSystem.dual_toArithmeticSystem,T.mon_dual]
    exact sq
  · let : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim ..⟩
    have s := Shore.seeded aux big h pol g u
    rw [HodgeSystem.dual_twice] at s
    exact s.of_sq ((append X).trans ((HodgeSystem.SQ.refl X).tensor unit))

#print axioms DualSupply.of_top
#print axioms DualSupply.of_restriction
#print axioms DualSupply.seeded
end AbsoluteHodge.Bridge.RankTest.Tate
