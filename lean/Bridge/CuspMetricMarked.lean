module
public import Bridge.ReadingUniform
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
/-! Uniform marked length estimate for all metrics on the moving fibre
cohomologous to the pullback of a single ambient Kähler form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Matrix Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo Cell
open Kahler TopologicalSpace
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact Groups RankTest
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
  DrCmp.assembled IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {z : ℂ} (h : A.Q.C.Good x z)
local notation "G₀" => A.alongFiber x
local notation "V₀" => middleTwist A.Q.R a
local notation "P₀" => A.Q.pol.polar.choose
local notation "Y₀" => A.moving x z

attribute [local instance] moving_manifold moving_compact
open IteratedPeriods.Monodromy MumfordTate.Spec Form
local notation "J₀" => Fin A.Q.rank × Unit

theorem actual_length_modified (ha : 2*(a:ℤ) = (M.d:ℤ)) (τ : KForm ((G₀).total.pt (G₀).s))
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    [CompactSpace ((A.alongFiber x).total.pt (A.alongFiber x).s)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℂ} (hw : A.Q.C.Good x w) (u : J₀ → ℂ)
        {α : Form (A.moving x w)}, α.HasDeg M.d → d α = 0 →
        (restrictSmooth ℂ _).H M.d (readEquiv A.Q.m (A.penOver x w) u) = integralClass M.d α →
      let F := ((V₀).fiber (A.penOver x w)).F
      ∀ S : KForm (A.moving x w), S.betti = (A.movingK x hw τ).betti →
      (P₀).lengthSq F u ≤ C * (hodgeEnergy S M.d α).re := by
  by_cases ex : ∃ z, A.Q.C.Good x z
  case neg => exact ⟨1,one_pos,fun {w} hw => (ex ⟨w,hw⟩).elim⟩
  obtain ⟨z,hz⟩ := ex
  obtain ⟨B,hB⟩ := A.moving_lef x hz τ
  obtain ⟨L,k⟩ := A.lef_matrix x τ.betti hz hB
  let D : Mat (J₀) := Matrix.of fun j l => L j.1 l.1
  obtain ⟨C,pos,H⟩ := length_control D P₀
  refine ⟨C,pos,?_⟩
  intro w hw u α da ca read F S eq
  obtain ⟨E,hE⟩ := A.moving_lef x hw τ
  have coeff : ∀ j l : J₀, E (readEquiv A.Q.m (A.penOver x w) (Pi.single j 1))
      (readEquiv A.Q.m (A.penOver x w) (Pi.single l 1)) = D j l := by
    intro j l
    rw [read_single,read_single]
    exact k hw hE j.1 l.1
  have hb : (cupOp ℂ (A.moving x w)).LefForm M.d S.betti M.d E := by
    rw [eq]
    unfold movingK
    rw [τ.pull_betti]
    exact hE
  have m := A.chart_metric x (z := w) ha S
  have hd := A.moving_dimension x w
  exact m.exact_bound hd hb coeff pos H u da ca read

#print axioms actual_length_modified
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
