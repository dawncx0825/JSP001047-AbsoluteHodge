module
public import Bridge.ReadingFiltered
public import Bridge.LefEmbedding
public import Bridge.LefMatrix
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
/-! Use the induced Kähler metric on the actual nearby fibers. -/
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

theorem main_regular : Smooth A.Q.main.π ∧ IsProjective A.Q.main.π ∧
    ∀ y, A.Q.main.π.rdim y = M.d := by
  have p := (A.sweep.fibers.cart (Sp.map A.Q.k.ψ)).pb
  have : Smooth A.sweep.fibers.π := A.sweep.transverse.smooth
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) p A.sweep.transverse.smooth,
    IsProjective.of_isPullback p A.sweep.proj,
    fun y => (Scheme.Hom.rdim_baseChange p y).trans (A.sweep.dim _)⟩

theorem moving_dimension (w : ℂ) : PureDim (A.moving x w) M.d := by
  obtain ⟨sm,_,dim⟩ := A.main_regular
  exact pureDim_pt _ dim

theorem moving_compact (w : ℂ) : CompactSpace (A.moving x w) := by
  have := A.main_regular.2.1
  exact A.Q.main.π.compactSpace_an _

theorem moving_manifold (w : ℂ) : CManifold (A.moving x w) := by
  have := A.main_regular.1
  unfold moving
  infer_instance

attribute [local instance] moving_manifold moving_compact

abbrev movingK (τ : KForm ((G₀).total.pt (G₀).s)) :=
  τ.pull (A.fixedMap x h) (A.fixedEmbedding x h).holImmersion

theorem chart_metric (ha : 2*(a:ℤ) = (M.d:ℤ)) (τ : KForm (Y₀)) :
    FiberMetric τ P₀ ((V₀).fiber (A.penOver x z)).F a M.d
      (readEquiv A.Q.m (A.penOver x z)) := by
  obtain ⟨sm,pr,_⟩ := A.main_regular
  exact read_metric A.Q.m (A.penOver x z) τ A.Q.R A.Q.rail a ha
    (A.Q.pol.polar.choose_spec.anti _)

theorem moving_lef (τ : KForm ((G₀).total.pt (G₀).s))
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    [CompactSpace ((A.alongFiber x).total.pt (A.alongFiber x).s)] :
    ∃ B : A.lefSpace x z, A.isLef x τ.betti h M.d B := by
  let t := A.movingK x h τ
  obtain ⟨B,hB,_⟩ := t.positive_lefForm (A.moving_dimension x z) M.d
  obtain ⟨D,hD,_⟩ := t.bettiIso_cup.exists_lefForm_equiv t.negative hB
  have e : t.bettiIso 2 t.ω = t.betti := (t.bettiIso_apply t.ω).trans t.betti_eq.symm
  rw [e,show t.betti = _ from τ.pull_betti (A.fixedMap x h) (A.fixedEmbedding x h).holImmersion] at hD
  exact ⟨D,hD⟩

#print axioms main_regular
#print axioms moving_dimension
#print axioms chart_metric
#print axioms moving_lef
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
