module
public import Bridge.CuspMinus
public import Bridge.CuspRelative
public import Bridge.CuspClassSquare

/-! A full specialization with a central minus subspace supplies
the relative criterion. The Hodge tests are at injective markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Puiseux
open Disk Disk.Shore
set_option maxHeartbeats 1800000

variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n]

theorem RelativeData.of_minus {Z : HodgeSystem 2 W n}
    {C : Cage W} {T : C.TangentialMarking} {I J K L : FI} [Nonempty K] [Unique L]
    {X : HodgeSystem 2 W I} {Y : HodgeSystem 2 C.W J}
    {V : HodgeSystem 2 C.W K} {R : HodgeSystem 2 W L}
    {d : ℤ} (q : (Y.tensor (HodgeSystem.tate 2 C.W d)).Map V)
    {s : W.Mark} {z : ℂ} {N : Type} [Fintype N]
    (P : Matrix J N ℚ) (ι : Matrix N I ℚ)
    (τ : (N → ℚ) →ₗ[ℚ] (N → ℚ))
    (aux : C.aux = 1) (big : C.large) (pol : V.IntegralVariation 0)
    (nil : IsNilpotent (T.monC V - 1))
    (dual : (V.dual.tensor (R.pull (down C))).IntegralVariation 0)
    (gen : C.Generates (V.dual.tensor (R.pull (down C))))
    (hs : Function.Injective (W.loc s)) (hz : C.Good s z)
    (sq : FiniteSquare T s z X Y (P * ι))
    (sp : Function.Injective P.mulVec) (inc : Function.Injective ι.mulVec)
    (minus : ∀ x, τ (ι *ᵥ x) = -(ι *ᵥ x))
    (ambient : ∀ y : J → ℚ, q.β *ᵥ (fun j => y j.1) = 0 →
      ∃ a, τ a = a ∧ P *ᵥ a = y)
    (turn : (T.mon Y.toArithmeticSystem).val * P = P)
    (neg : NegativeLifts ((X.tensor (HodgeSystem.tate 2 W d)).fiber s)
      (T.monC V) ((projected q (P * ι)).map (algebraMap ℚ ℂ)))
    (hor : (X.tensor (HodgeSystem.tate 2 W d)).Horizontal)
    (test : ∀ x, Function.Injective (W.loc x) →
      ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
        Approaches ((X.tensor (HodgeSystem.tate 2 W d)).fiber x)
          (T.monC V) (T.flag V x) ((projected q (P * ι)).map (algebraMap ℚ ℂ)) w)
    (part : Z.SQ ((X.tensor (HodgeSystem.tate 2 W d)).dual.tensor R)) :
    RelativeData Z := by
  refine ⟨C,T,I,J,K,L,inferInstance,inferInstance,X,Y,V,R,d,q,s,z,P * ι,aux,big,
    pol,nil,dual,gen,hs,hz,sq,projected_injective q P ι τ sp inc minus ambient,
    projected_fixed q _ (by rw [← Matrix.mul_assoc,turn]),neg,?_,part⟩
  obtain ⟨w,hw,_⟩ := test s hs
  exact fun x => ⟨w,hw,approach_everywhere pol nil hor test x w hw⟩

#print axioms RelativeData.of_minus
end AbsoluteHodge.Bridge.RankTest
