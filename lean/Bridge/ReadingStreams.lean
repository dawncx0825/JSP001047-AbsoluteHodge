module
public import Bridge.ReadingReal
public import Bridge.CuspWeightRepresentative
public import Bridge.CuspFlagRepresentative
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
    (ha : 2*(a:ℤ) = (M.d:ℤ)) [hs : Smooth (boundarySource M y).π]
    (x : I × Unit → ℂ)
local notation "M₀" => (RankTest.middleTwist R a).dual.fiber y
local notation "j₀" => (v₀).an t₀
local notation "A₀" => Form ((Z₀).pt t₀)
include hr ha hs

theorem from_flag (r : ℤ) (h : x ∈ (M₀).F r) :
    ∃ φ : A₀, φ.HasDeg ((M.d:ℤ)-1) ∧ (∀ z, φ.ZeroAt (j₀ z)) ∧
      ∀ t ∈ 𝓝ˢ (range j₀), ∃ (α β θ : A₀) (l : Set ((Z₀).pt t₀)),
        α.HasDeg M.d ∧ β.HasDeg M.d ∧ β.IsFil (r+a) ∧
        Matches M c rfl y x α ∧ IsCompact l ∧ l ⊆ t ∧ θ.SupportedIn l ∧
        α - β = d θ * φ := by
  let := Geo.Mixed.assembled
  obtain ⟨sx,px,cl,pd⟩ := smooth_proj M y
  have hf := (support_filtrations M y c R hr ha x r).1 h
  obtain ⟨φ,deg,ze,cut⟩ := flag_representative v₀ hf
  refine ⟨φ,deg,ze,fun t ht => ?_⟩
  obtain ⟨α,β,θ,k,l,da,db,ca,fb,intg,kc,dk,ak,_,lc,lt,st,defect⟩ := cut t ht
  exact ⟨α,β,θ,l,da,db,fb,matches_of M c rfl y x kc dk ak ca intg,lc,lt,st,defect⟩

theorem from_weight (h : x ∈ (M₀).W (-1)) :
    ∃ (γ : A₀) (t : Set ((Z₀).pt t₀)), γ.HasDeg ((M.d:ℤ)-1) ∧ t ∈ 𝓝ˢ (range j₀) ∧
      ∀ θ : A₀, θ.HasDeg 0 → θ.SupportedIn t →
        (∀ᶠ z in 𝓝ˢ (range j₀), θ.EqAt (1 : A₀) z) →
        (-(d θ * γ)).HasDeg M.d ∧ Matches M c rfl y x (-(d θ * γ)) := by
  let := Geo.Mixed.assembled
  obtain ⟨sx,px,cl,pd⟩ := smooth_proj M y
  have hw := (support_filtrations M y c R hr ha x (-1)).2 h
  rw [show -1 + (M.d:ℤ) = (M.d:ℤ)-1 by omega] at hw
  obtain ⟨γ,t,dg,op,cut⟩ := weight_representative v₀ hw
  refine ⟨γ,t,dg,op,fun θ dt st eq => ?_⟩
  obtain ⟨da,ca,intg,k,kc,dk,ak⟩ := cut θ dt st eq
  exact ⟨da,matches_of M c rfl y x kc dk ak ca intg⟩

#print axioms from_flag
#print axioms from_weight
end AbsoluteHodge.Bridge.Affine.Pencil
