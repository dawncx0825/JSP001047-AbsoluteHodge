module
public import Bridge.GenericMatrix

/-! A single joint specialization for both arithmetic tests suffices.
The integral row is the one obtained by clearing the given Betti class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OrbitFrame Isolate Disk PeriodBounds.ArithmeticOrbits
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws

def JointComparison : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (_ : Y.Proj) (d : ℕ), Y.Dim d →
  ∀ (p n : ℕ) (m : Marking V (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) V.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 V (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber V.zero).F p →
  ∀ (H : Hall) (F : Pass H V) (C : GL (Option (Fin n)) H.A),
    F.Pointed → Function.Injective H.a →
    GeneralLinearGroup.map (H.eval H.zero) C = ((rowPanel X p).P V.zero)⁻¹ →
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧
      VariableDisplays (X := X.pull (F.comp g)) (int.pull (F.comp g)) p w
        (GeneralLinearGroup.map g.ψ C)

variable [CohomologyFiberLaws] [BettiMarkingLaws] [MarkedGeneratorLaws]

set_option maxHeartbeats 880000 in
theorem frame_fixed (conn : FilteredConnectionAgreement) (hc : JointComparison) : FrameFixed := by
  let := HorizontalClosure.holds
  intro V Y hY d hd p fr v hv
  obtain ⟨n,m,b,X,hl,hm,hg,int,hi⟩ := lattice_panel hY fr
  have hx := conn (geometric_source Y hY).compatible hm
  obtain ⟨w,a,ha⟩ := clear_row (fun j => (geometricBasis m V.zero).repr v j)
  have hw := hodge_cleared ha (geometric_hodge hY m hm.toDefinesRail v hv)
  obtain ⟨H,F,C,hF,hj,hC⟩ := generic_matrix V ((rowPanel X p).P V.zero)⁻¹
  obtain ⟨D,g,hg',hD⟩ := hc V Y hY d hd p n m b X hl hm hg hx hi int w hw H F C hF hj hC
  have hC' : GeneralLinearGroup.map (D.eval D.zero) (GeneralLinearGroup.map g.ψ C) =
      ((rowPanel X p).P V.zero)⁻¹ := by
    rw [← hC]
    apply Units.ext
    change (C.val.map g.ψ).map (D.eval D.zero) = C.val.map (H.eval H.zero)
    rw [g.eval_matrix,hg']
  refine ⟨D,F.comp g,hF.comp hg',?_⟩
  intro ι _ α k idx c s γ β ht
  exact fixedQ_after_pass hY hd v m (hF.comp hg') hm.toDefinesRail hv hx int ha hC' hD ht

theorem absolute_of_joint (conn : FilteredConnectionAgreement) (hc : JointComparison) :
    JSP001047 :=
  absolute_of_frames (frame_fixed conn hc)

end AbsoluteHodge.Bridge

