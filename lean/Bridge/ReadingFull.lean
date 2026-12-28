module
public import Bridge.ReadingEndpoint
public import Bridge.ReadingDecay
public import Bridge.OpenDeepMark
public import Bridge.OpenPoles
public import Bridge.OffReady
public import Bridge.CuspMetricLayer
public import Bridge.CuspMetricMarked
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


open Puiseux Disk.Layers.Front
variable (R : HodgeSystem 2 W I)



open Weights
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 420000

theorem deep_estimate (send : A.SendsAll b (A.origin b sp) x)
    (hr : b.DefinesRail R) (ha : 2*(a:ℤ) = (M.d:ℤ)) :
    A.deeper x b sp R := by
  intro j hj c hc ε pe
  letI := M.ft
  let k := (-j).toNat
  have pk : 0 < k := by unfold k; omega
  have jk : -(k:ℤ) = j := by unfold k;omega
  have : Smooth (G₀).X.π := (G₀).M.snc.smooth
  have : Smooth (G₀).total.π := (snc (G₀).M).smooth
  have : IsProjective (G₀).X.π := (G₀).M.projective
  have : IsProjective (G₀).total.π := projective (G₀).M
  have : CompactSpace ((G₀).X.pt (G₀).s) := (G₀).X.π.compactSpace_an (G₀).s
  have : CompactSpace ((G₀).total.pt (G₀).s) := (G₀).total.π.compactSpace_an (G₀).s
  obtain ⟨τ⟩ := projective_kForm (G₀).s (G₀).total.π
  obtain ⟨T⟩ := (G₀).mask_exists
  obtain ⟨u,hu,read⟩ := A.read_normal x b sp T send c
  have hw : u ∈ ((middleTwist R a).dual.fiber (A.route.lift x)).W (-(k:ℤ)) := by
    rw [jk]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc) hu
  obtain ⟨α,γ,_,ma,near⟩ := marked_deep_open M (A.route.lift x) b R hr ha u k pk hw
  obtain ⟨S,hS,dis,supp⟩ := ma.support
  obtain ⟨P,_,hp⟩ := (G₀).all_component_poles
  obtain ⟨t,r,C,pt,_,pC,profiles⟩ := A.component_profiles x T P hp
  have correct := corrected_layer P hp hS ((G₀).disjoint_components dis) supp near pk
  obtain ⟨K,hK,energy⟩ := (G₀).uniform_layer_estimate T P τ M.d k γ near.deg
  obtain ⟨B,pB,bound⟩ := A.actual_length_modified x ha τ
  apply Eventually.frequently
  filter_upwards [along_im.eventually (read ma), profiles, (shrinking pt).eventually correct,
    absorb_power j hj C (B*(A.Q.rank:ℝ)*K) pe] with y hy py ey small
  obtain ⟨g,dc,eq⟩ := hy
  obtain ⟨pos,le,L,_,off⟩ := py
  have df := (A.fixedEmbedding x g).holImmersion
  have hd := A.moving_dimension x (Complex.I*y)
  obtain ⟨Q,hQ,he⟩ := energy L pos.le le (A.fixedMap x g) df hd
  have cor := T.corrected_mix_class P (A.fixedMap x g) (fun z => (df.holAt z).smoothAt)
    L (trunc k γ) α (off g) dc M.d
  dsimp only at cor
  rw [ey L] at cor
  have rv := (eq_drIso_cls_iff dc _).mpr eq
  rw [← cor.2] at rv
  have deg := layer_deg (fun i => (P i).g L) (fun i => (P i).g_degree L) near.deg k
  have da := pull_global_deg (f := A.fixedMap x g) (fun z => (df.holAt z).smoothAt)
    ((G₀).spread_deg T.dt deg.neg)
  have h := bound g _ da cor.1 ((eq_drIso_cls_iff cor.1 _).mp rv) Q hQ
  apply small
  exact uniform_real pB hK (pow_nonneg pos.le k)
    (A.volume_bound x (z := Complex.I*y) ha Q) h (by rw [Complex.ofReal_pow]; exact he)

theorem unconditional_deep : DeepWeights := by
  intro H inj L a n hn c S pos hd aff pc lat hr int bet A g rel v z near send
  exact A.deep_estimate A.Q.H.zero c v S (send _) hr hd

theorem absolute_hodge_full : JSP001047 := absolute_of_deep unconditional_deep

#print axioms deep_estimate
#print axioms unconditional_deep
#print axioms absolute_hodge_full
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
