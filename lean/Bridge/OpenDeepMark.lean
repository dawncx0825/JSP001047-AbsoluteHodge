module
public import Bridge.OpenBase
public import Bridge.OpenDeep
public import Bridge.OpenExterior
public import Bridge.OffEquations
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
/-! Compactly supported weight classes at any mark, with primitive
equations on neighborhoods of all the required intersections. -/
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
theorem marked_deep_open (k : ℕ) (hk : 0 < k) (h : x ∈ (M₀).W (-(k:ℤ))) :
    ∃ (α : Form ((G₀).X.pt (G₀).s)) (γ : Cube M.Label → Form ((G₀).X.pt (G₀).s)),
      α.HasDeg M.d ∧ OpenMatch (readSum M c rfl y x) α ∧
      Axis.Neighborhood (fun i => {z | z.val.support ∈ (M.D i).support}) M.d k α γ := by
  let := Geo.Mixed.assembled
  obtain ⟨α,da,ma⟩ := read_representative M c rfl y x
  have hw := (support_filtrations M y c R hr ha x (-(k:ℤ))).2 h
  rw [show -(k:ℤ) + (M.d:ℤ) = (M.d:ℤ)-k by omega] at hw
  obtain ⟨γ,eg⟩ := Axis.base_weight M q₀ (s := RingHom.id ℂ)
    (n := M.d) (k := k) (u := supportClass M c rfl y x)
    (x := read_open M c rfl y x) (α := α) (from_read_open M c rfl y x) da ma hk hw
  obtain ⟨u,eu⟩ := descend_equations M y eg
  have m := descend_open M c rfl y x ma
  have sub (i : M.Label) : Axis.components (X := M.bar) (G₀).s M.D i ⊆ (G₀).bdry := by
    intro z hz
    change z.val.support ∉ range M.j.hom
    rw [M.range]
    exact fun e => e i hz
  letI := M.ft
  obtain ⟨η,eη⟩ := Axis.extend_equations (X := M.cube) M.isClosedCube M.snc M.projective
    (G₀).s sub m eu
  exact ⟨descend M y α,η,pull_global_deg (fun z => (return_hol c₀ l₀ z).smoothAt) da,m,eη⟩

#print axioms marked_deep_open
end AbsoluteHodge.Bridge.Affine.Pencil
