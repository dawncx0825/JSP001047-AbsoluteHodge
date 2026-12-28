module
public import Bridge.ReadingNormal
public import Bridge.CuspLogSupport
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

theorem uniform_real {C K u E : ℝ} {n N : ℕ} (hc : 0 < C) (hk : 0 ≤ K)
    (hu : 0 ≤ u) (hn : n ≤ N) {V : ℂ} (e : E ≤ C * V.re)
    (v : V ≤ (n:ℂ) * ((K:ℂ) * u)) :
    E ≤ (C * (N:ℝ) * K) * u := by
  have h : V.re ≤ (n:ℝ) * (K * u) := by
    simpa using v.1
  calc
    _ ≤ C * ((n:ℝ) * (K*u)) := e.trans (mul_le_mul_of_nonneg_left h hc.le)
    _ ≤ C * ((N:ℝ) * (K*u)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hk hu)) hc.le
    _ = _ := by ring

theorem actual_negative (send : A.SendsAll b (A.origin b sp) x)
    (R : HodgeSystem 2 W I) (hr : b.DefinesRail R)
    (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a)
    (c : I × Unit → ℂ) (hc : c ∈ ((middleTwist R a).dual.fiber (A.route.lift x)).W (-1))
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ z in J₀, (Q₀).lengthSq (((U₀).fiber (A.penOver x z)).F) ((D₀) *ᵥ c) < ε := by
  have : Smooth (G₀).X.π := (G₀).M.snc.smooth
  have : Smooth (G₀).total.π := (snc (G₀).M).smooth
  have : IsProjective (G₀).X.π := (G₀).M.projective
  have : IsProjective (G₀).total.π := projective (G₀).M
  have : CompactSpace ((G₀).X.pt (G₀).s) := (G₀).X.π.compactSpace_an (G₀).s
  have : CompactSpace ((G₀).total.pt (G₀).s) := (G₀).total.π.compactSpace_an (G₀).s
  obtain ⟨τ⟩ := projective_kForm (G₀).s (G₀).total.π
  obtain ⟨T⟩ := (G₀).mask_exists
  obtain ⟨u,hu,read⟩ := A.read_normal x b sp T send c
  obtain ⟨γ,t,dg,ht,m⟩ := marked_weight_open M (A.route.lift x) b R hr ha u
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc) hu)
  obtain ⟨P,zero⟩ := (G₀).pole_exists
  obtain ⟨r,pr,hr⟩ := P.outer_exists zero ht
  have dg' : γ.HasDeg ((M.d-1:ℕ):ℤ) := by rwa [show ((M.d-1:ℕ):ℤ) = (M.d:ℤ)-1 by omega]
  obtain ⟨K,hK,energy⟩ := (G₀).fiber_energy T P τ M.d dg'
  obtain ⟨C,pC,bound⟩ := A.actual_length x ha τ
  let B := C * (A.Q.rank:ℝ) * K
  have hB : 0 ≤ B := by unfold B; positivity
  let δ := ε / (B+1)
  have pδ : 0 < δ := div_pos pe (by positivity)
  have small : B * δ < ε := by
    rw [show B * δ = B * ε / (B+1) by unfold δ; ring, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨D⟩ := profile_exists pr pδ
  have z := m _ (P.cutoff_degree D) (P.supported D hr) (P.one_near D fun y hy => (zero y).mpr hy)
  rw [P.d_cutoff,neg_mul,neg_neg] at z
  filter_upwards [read z.2] with w hw
  obtain ⟨g,dc,eq⟩ := hw
  have df := (A.fixedEmbedding x g).holImmersion
  have da := pull_global_deg (f := A.fixedMap x g) (fun y => (df.holAt y).smoothAt)
    ((G₀).spread_deg T.dt z.1)
  exact lt_of_le_of_lt (uniform_real pC hK pδ.le (A.volume_bound x (z := w) ha (A.movingK x g τ))
    (bound g _ da dc eq).1 (energy D pδ.le _ df (A.moving_dimension x w))) small

#print axioms actual_negative
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
