module
public import Bridge.OpenBase
public import Bridge.OpenFlag
public import Bridge.OffDescend
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
/-! A filtered representative of the original marked class, for any
number of boundary components and all Hodge filtration indices. -/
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


theorem descend_flag {p : ℤ} {α γ : A₀} (flag : (α + d γ).IsFil p) :
    (descend M y α + d (descend M y γ)).IsFil p := by
  have a : (descend M y (α + d γ)).IsFil p :=
    pull_global_fil (return_hol c₀ l₀) flag
  have e : d (descend M y γ) = descend M y (d γ) := Form.d_pull γ
  rw [e]
  unfold descend at *
  erw [map_add] at a
  exact a

include hr ha
theorem marked_flag_open (r : ℤ) (h : x ∈ (M₀).F r) :
    ∃ α γ : Form ((G₀).X.pt (G₀).s), α.HasDeg M.d ∧ OpenMatch (readSum M c rfl y x) α ∧
      γ.HasDeg ((M.d:ℤ)-1) ∧ (α + d γ).IsFil (r+a) ∧
      ∀ i, Axis.along M.cube (G₀).s Cube.empty i γ = 0 := by
  let := Geo.Mixed.assembled
  obtain ⟨α,da,ma⟩ := read_representative M c rfl y x
  have hf := (support_filtrations M y c R hr ha x r).1 h
  obtain ⟨γ,dg,fg,vg⟩ := Axis.base_flag M q₀ (s := RingHom.id ℂ)
    (n := M.d) (p := r+a) (u := supportClass M c rfl y x)
    (x := read_open M c rfl y x) (α := α) (from_read_open M c rfl y x) da ma hf
  refine ⟨descend M y α,descend M y γ,?_,descend_open M c rfl y x ma,?_,
    descend_flag M y fg,descend_along M y γ vg⟩
  · exact pull_global_deg (fun z => (return_hol c₀ l₀ z).smoothAt) da
  · exact pull_global_deg (fun z => (return_hol c₀ l₀ z).smoothAt) dg

#print axioms marked_flag_open
end AbsoluteHodge.Bridge.Affine.Pencil
