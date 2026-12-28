module
public import Bridge.OrbitRealLattice

/-! Reduction at a specified point of a smooth projective family.
The only comparisons requested are for the actual integral geometric
panel of that family, in degree 2p, and a marked integral row in Fᵖ. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Isolate OrbitFrame
open scoped BSD.Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {p : ℕ} {ι : Type} [Fintype ι] {g : ι → W.A}

def GeometricDisplays (Y : QP W.A) (p : ℕ) : Prop :=
  ∀ {n : ℕ} (m : Marking W (Fin n) (Cell.single (asSFT Y)) (2*(p:ℤ)))
    (b : Module.Basis (Fin n) W.A ((Cell.single (asSFT Y)).HN (2*(p:ℤ))))
    (X : Panel 2 W (Fin n)), m.Lattice → m.DefinesPeriodFrame b X → X.Geo →
    X.Sound → X.toArithmeticSystem.BettiIntegral → ∀ (int : X.toArithmeticSystem.Integral)
    (w : Fin n → ℤ), (fun j => (w j : ℂ)) ∈ (X.fiber W.zero).F p → BothDisplays int p w

variable [CohomologyFiberLaws] [BettiMarkingLaws] [MarkedGeneratorLaws] [HorizontalClosure]

include hd in
theorem trailFixedQ_of_frame (conn : FilteredConnectionAgreement)
    (hf : HasFrame Y (2*(p:ℤ))) (hc : GeometricDisplays (W := W) Y p)
    (v : qFiber Y (2*(p:ℤ)) W.zero)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p) :
    trailFixedQ hY v g := by
  obtain ⟨n,m,b,X,hl,hm,hg,int,hi⟩ := lattice_panel hY hf
  have hx := conn (geometric_source Y hY).compatible hm
  obtain ⟨w,a,ha⟩ := clear_row (fun j => (geometricBasis m W.zero).repr v j)
  have hw := hodge_cleared ha (geometric_hodge hY m hm.toDefinesRail v hv)
  exact trailFixedQ_of_displays hY hd v m hm.toDefinesRail hv hx int ha
    (hc m b X hl hm hg hx hi int w hw)

end AbsoluteHodge.Bridge.Disk
