module
public import Bridge.RankMoving

/-! Two tests after a common spreading. The finite-level marking
and the choice of a return trail are supplied by the proof. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def PureComparison : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
    ∀ (H : Hall) (F : Pass H V), F.Pointed → Function.Injective H.a →
    ∃ (D : Hall) (f : Pass D H), f.Pointed ∧
      Coarse (X := X.pull (F.comp f)) (int.pull (F.comp f)) p ∧
      ∀ {ι : Type} [Fintype ι] {g : ι → D.A} {a : ℕ} {idx : Fin (a+1) → ι},
        Generates D g → Transcendental ℚ (D.a (g (idx 0))) →
        ∀ {c : ℕ → Couple D g idx} {k : Stage} {γ α : ℝ}, Trail c k γ α →
          Fine (fun j => Gamma (rowSystem X.toArithmeticSystem p)
            ((F.comp f).comp (c j).pass)) k w

theorem of_pure (h : PureComparison) : HodgeTests := by
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw r hr
  obtain ⟨H,F,hF,hj,four⟩ := level_pass (rowSystem_integral int p)
  obtain ⟨D,f,hf,coarse,fine⟩ := h V Y hY d hd p n m b X hl hm hg hx hi int w hw H F hF hj
  let u := F.comp f
  have hu : u.Pointed := hF.comp hf
  obtain ⟨ι,i,g,a,idx,e,trn,c,k,γ,α,tr⟩ := PanelScreen.after_pass u hu r hr
  refine ⟨D,u,hu,coarse,ι,i,g,a,idx,e,c,k,γ,α,tr,?_⟩
  refine fine_exclusion (fun j => four _ (f.comp (c j).pass)) ?_
  exact fine tr.gen trn tr

theorem absolute_of_pure (h : PureComparison) : JSP001047 :=
  absolute_of_hodge_tests (of_pure h)

#print axioms absolute_of_pure
#check absolute_of_pure
end AbsoluteHodge.Bridge.RankTest
