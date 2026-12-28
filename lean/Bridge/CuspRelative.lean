module
public import Bridge.K1Arithmetic
public import Bridge.CuspMovingSeed

/-! Specialize the relative criterion to the two panels on a common base.
All references to the limiting Hodge system are discharged by moving_seed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Puiseux
open Disk Disk.Shore
set_option maxHeartbeats 1800000

variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n]

def RelativeData (Z : HodgeSystem 2 W n) : Prop :=
  ∃ (C : Cage W) (T : C.TangentialMarking) (I J K L : FI) (_ : Nonempty K) (_ : Unique L)
    (X : HodgeSystem 2 W I) (Y : HodgeSystem 2 C.W J)
    (V : HodgeSystem 2 C.W K) (R : HodgeSystem 2 W L)
    (d : ℤ) (q : (Y.tensor (HodgeSystem.tate 2 C.W d)).Map V)
    (s : W.Mark) (z : ℂ) (B : Matrix J I ℚ),
    C.aux = 1 ∧ C.large ∧ V.IntegralVariation 0 ∧ IsNilpotent (T.monC V - 1) ∧
    (V.dual.tensor (R.pull (down C))).IntegralVariation 0 ∧
    C.Generates (V.dual.tensor (R.pull (down C))) ∧
    Function.Injective (W.loc s) ∧ C.Good s z ∧ FiniteSquare T s z X Y B ∧
    Function.Injective (projected q B).mulVec ∧
    (T.mon V.toArithmeticSystem).val * projected q B = projected q B ∧
    NegativeLifts ((X.tensor (HodgeSystem.tate 2 W d)).fiber s)
      (T.monC V) ((projected q B).map (algebraMap ℚ ℂ)) ∧
    (∀ x, ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
      Approaches ((X.tensor (HodgeSystem.tate 2 W d)).fiber x)
        (T.monC V) (T.flag V x) ((projected q B).map (algebraMap ℚ ℂ)) w) ∧
    Z.SQ ((X.tensor (HodgeSystem.tate 2 W d)).dual.tensor R)

theorem RelativeData.seeded {Z : HodgeSystem 2 W n} (data : RelativeData Z) : Z.Seeded := by
  obtain ⟨C,T,I,J,K,L,hK,hL,X,Y,V,R,d,q,s,z,B,a,l,pol,nil,dual,gen,hs,hz,
    levels,inj,fix,neg,app,part⟩ := data
  exact (moving_seed a l pol nil dual gen hs hz q levels inj fix neg app).of_sq part

def RelativePair (X : Panel 2 W n) (p : ℕ) : Prop :=
  RelativeData (raised (rowPanel X p) p).toHodgeSystem ∧ RelativeData (rowPanel X p).toHodgeSystem

abbrev RelativeSpreading := CommonSpreading @RelativePair

theorem cusp_of_relative (h : RelativeSpreading) : CuspSpreading := by
  intro V Y proj d dim p m frame b X hl hm geo sound hi int H F pt inj
  obtain ⟨D,f,hf,r,u⟩ := h V Y proj d dim p m frame b X hl hm geo sound hi int H F pt inj
  exact ⟨D,f,hf,r.seeded,u.seeded⟩

theorem absolute_of_relative (h : RelativeSpreading) : JSP001047 :=
  absolute_of_cusp (cusp_of_relative h)

#print axioms RelativeData.seeded
#print axioms cusp_of_relative
#print axioms absolute_of_relative
#check absolute_of_relative
end AbsoluteHodge.Bridge.RankTest
