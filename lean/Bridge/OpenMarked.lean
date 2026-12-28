module
public import Bridge.ReadingReal
public import Bridge.OpenWeight
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
/-! The actual marked compact cohomology class, at every point of
the base marking space, with both filtrations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))

open Disk Disk.Shore.Compact Groups
attribute [local instance] ArtinKit.assembled
variable (y : W.Mark)
local notation "G₀" => overMark M y

open Analytic Geo Form Topology Set
set_option quotPrecheck false
local notation "q₀" => (W.loc y).toRingHom
local notation "g₀" => Sp.map q₀
local notation "t₀" => Sp.pt (RingHom.id ℂ)
local notation "c₀" => (G₀).X.cart g₀
local notation "l₀" => afterPt q₀
local notation "v₀" => (G₀).bdryAlg.baseChange g₀
local notation "w₀" => SFT.comm_baseChange (G₀).bdryAlg g₀

open Filter
local notation "Z₀" => (G₀).X.baseChange g₀
variable {a : ℕ} (c : Marking W I (single M.U) M.d)
    (R : HodgeSystem 2 W I) (hr : c.DefinesRail R)
    (ha : 2*(a:ℤ) = (M.d:ℤ))
    (x : I × Unit → ℂ)
local notation "M₀" => (RankTest.middleTwist R a).dual.fiber y
local notation "j₀" => (v₀).an t₀
local notation "A₀" => Form ((Z₀).pt t₀)
include hr ha
theorem marked_vanish (h : x ∈ (M₀).W (-1)) :
    πH ℂ (subVal (G₀).bdry) M.d (readSum M c rfl y x) = 0 := by
  let := Geo.Mixed.assembled
  obtain ⟨sx,px,cl,pd⟩ := smooth_proj M y
  have hw := (support_filtrations M y c R hr ha x (-1)).2 h
  have f := pullB_mem_W (inCone (singleMap v₀)) hw
  rw [projective_W_bot (RingHom.id ℂ) ℂ (Z₀) (show -1 + (M.d:ℤ) < M.d by omega),
    Submodule.mem_bot] at f
  have k : πH ℂ (j₀) M.d (pairB t₀ ℂ M.d v₀ (supportClass M c rfl y x)) = 0 := by
    rw [πH_pairB,f,map_zero]
  erw [read_cart M c rfl y x,πH_relPullH,πH_relPullH,pullH_id] at k
  apply (pullH_bijective ℂ ((c₀).an l₀) ((c₀).ptHomeo l₀).isHomeomorph M.d).injective
  erw [map_zero]
  exact k

attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

theorem marked_weight_open (h : x ∈ (M₀).W (-1)) :
    ∃ (γ : Form ((G₀).X.pt (G₀).s)) (t : Set ((G₀).X.pt (G₀).s)),
      γ.HasDeg ((M.d:ℤ)-1) ∧ t ∈ 𝓝ˢ (G₀).bdry ∧
      ∀ θ : Form ((G₀).X.pt (G₀).s), θ.HasDeg 0 → θ.SupportedIn t →
        (∀ᶠ z in 𝓝ˢ (G₀).bdry, θ.EqAt (1 : Form ((G₀).X.pt (G₀).s)) z) →
        (-(d θ * γ)).HasDeg M.d ∧ OpenMatch (readSum M c rfl y x) (-(d θ * γ)) := by
  have : Smooth (G₀).X.π := M.snc.smooth
  have : IsProjective (G₀).X.π := M.projective
  have : CompactSpace ((G₀).X.pt (G₀).s) := (G₀).X.π.compactSpace_an (G₀).s
  exact weight_open ((G₀).X.bettiRegular (G₀).s)
    ((G₀).closed_regular (G₀).U.isOpen.isClosed_compl)
    (SFT.isClosed_anSet (G₀).s (G₀).U.isOpen.isClosed_compl).isCompact
    (marked_vanish M y c R hr ha x h)

#print axioms marked_vanish
#print axioms marked_weight_open
end AbsoluteHodge.Bridge.Affine.Pencil
