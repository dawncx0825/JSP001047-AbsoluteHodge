module
public import Bridge.JointTarget
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent

/-! A pointed refinement containing the fourth roots of unity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OrbitFrame Isolate Disk PeriodBounds.ArithmeticOrbits
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws

open PeriodBounds.ReturnBounds

theorem with_imaginary_unit (H : Hall) :
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧ Function.Injective D.a ∧ Complex.I ∈ D.E := by
  obtain ⟨D,g,hg,hi,hz⟩ := generic_pass H (fun _ : Unit => Complex.I)
  obtain ⟨t,ht⟩ := hz ()
  have e : t ^ 2 = -1 := by
    apply hi
    rw [map_pow,map_neg,map_one,ht,Complex.I_sq]
  have h : IsIntegral D.E t :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [e]; exact isIntegral_one.neg)
  obtain ⟨c,hc⟩ := Geometric.scalar D.geometric h
  refine ⟨D,g,hg,hi,?_⟩
  rw [← hc,D.a.commutes] at ht
  exact ht ▸ c.property

def TestsOverI : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
  ∀ (H : Hall) (F : Pass H V) (C : GL (Option (Fin n)) H.A),
    F.Pointed → Function.Injective H.a → Complex.I ∈ H.E →
    GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P V.zero)⁻¹ →
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧
      VariableDisplays (X := X.pull (F.comp g)) (int.pull (F.comp g)) p w
        (GeneralLinearGroup.map g.ψ C)

theorem joint_of_tests (h : TestsOverI) : JointComparison := by
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw H F C hF _ hC
  obtain ⟨K,g,eg,ik,ii⟩ := with_imaginary_unit H
  have e : GeneralLinearGroup.map (K.eval K.zero) (GeneralLinearGroup.map g.ψ C) =
      ((rowPanel X p).P V.zero)⁻¹ := by
    rw [← hC]
    apply Units.ext
    change (C.val.map g.ψ).map (K.eval K.zero) = C.val.map (H.eval H.zero)
    rw [g.eval_matrix,eg]
  obtain ⟨D,t,et,ht⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int w hw
    K (F.comp g) _ (hF.comp eg) ik ii e
  exact ⟨D,g.comp t,eg.comp et,ht⟩

end AbsoluteHodge.Bridge

