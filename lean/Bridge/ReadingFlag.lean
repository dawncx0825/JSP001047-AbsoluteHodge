module
public import Bridge.ReadingRates
public import Bridge.CuspVariableFlag
public import Bridge.CuspMetricPencil
import OAI.NumberTheory.Transcendence.Geo.Kahler.Scheme
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! A single mask gives actual period representatives of every match,
at arbitrary markings and sufficiently high in the half plane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Set Topology
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
    IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {I : Type} [Fintype I] [DecidableEq I]
    (b : Marking W I (Cell.single M.U) M.d)
open RankTest RankTest.Tate Matrix Module Kahler Form
variable (sp : Before (i := (M.d:ℤ)) A) (L : Fiber.Mask (A.alongFiber x))
local notation "G₀" => A.alongFiber x
local notation "J₀" => comap Complex.im atTop
local notation "D₀" => Matrix.map (specialized M b rfl sp) (algebraMap ℚ ℂ)
local notation "U₀" => middleTwist A.Q.R a
local notation "Q₀" => A.Q.pol.polar.choose
attribute [local instance] DrCmp.assembled moving_manifold moving_compact ArtinKit.assembled

open scoped ComplexOrder
set_option maxHeartbeats 4600000


variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    [CompactSpace ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (P : LogPole ((A.alongFiber x).X.pt (A.alongFiber x).s))
    (τ : KForm ((A.alongFiber x).total.pt (A.alongFiber x).s))

def rapid : Prop := ∀ k : ℤ, ∀ᶠ y : ℝ in atTop, ∀ h : A.Q.C.Good x (Complex.I*y),
    L.OffPole P (A.fixedMap x h) (y^k)

theorem actual_flags (send : A.SendsAll b (A.origin b sp) x)
    (R : HodgeSystem 2 W I) (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a)
    (off : A.rapid x L P)
    (prep : ∀ j : ℤ, ∀ v ∈ ((middleTwist R a).dual.fiber (A.route.lift x)).F j,
      ∃ α : Form ((G₀).X.pt (G₀).s), α.HasDeg M.d ∧
        OpenMatch (readSum M b rfl (A.route.lift x) v) α ∧ L.Prepared P τ α (M.d-1) (j+a)) :
    MetricFlags ((middleTwist R a).dual.fiber (A.route.lift x)) (Q₀)
      (A.Q.T.flag (U₀) x) (D₀) := by
  intro j c hc l
  obtain ⟨u,hu,read⟩ := A.read_normal x b sp L send c
  obtain ⟨α,da,m,H⟩ := prep j u (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc) hu)
  have ed : ((M.d-1:ℕ):ℤ)+1 = (M.d:ℤ) := by omega
  have da' : α.HasDeg (((M.d-1:ℕ):ℤ)+1) := ed.symm ▸ da
  have main := L.variable_flag P τ α M.d da' H
  rw [ed] at main
  obtain ⟨N,δ,K,_,pd,hk,energy⟩ := main
  obtain ⟨C,pc,bound⟩ := A.actual_length x ha τ
  obtain ⟨k,step⟩ := along_rate l (C*(A.Q.rank:ℝ)*K) pd
  filter_upwards [along_im.eventually (read m),step,off (k*(N:ℤ))] with y hy dy oy
  obtain ⟨g,dc,eq⟩ := hy
  have df := (A.fixedEmbedding x g).holImmersion
  have ofy : L.OffPole P (A.fixedMap x g) ((y^k)^N) := by
    simpa only [_root_.zpow_mul,_root_.zpow_natCast] using oy g
  obtain ⟨v,f,dv,cv,ev,db,fb,le⟩ := energy _ dy.1 dy.2.1 _ df
    (A.moving_dimension x _) ofy dc
  have rv := (eq_drIso_cls_iff dc _).mpr eq
  rw [← ev] at rv
  obtain ⟨v',hv',le'⟩ := (bound g _ dv cv ((eq_drIso_cls_iff cv _).mp rv)).2 db fb
  rw [add_sub_cancel_right] at hv'
  exact ⟨v',hv',(uniform_real pc hk dy.1.le
    (A.volume_bound x (z := Complex.I*y) ha (A.movingK x g τ)) le' le).trans dy.2.2⟩

#print axioms actual_flags
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
