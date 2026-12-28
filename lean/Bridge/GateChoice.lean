module
public import Bridge.GateOpen
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! A simultaneous relative choice over an injectively marked base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
open Scheme.Hom LineBundle

open PeriodBounds.MarkedSystems
variable {R B : Type} [CommRing R] [CommRing B] {a : ℕ}
open PeriodBounds.GeometricFamilies IsLocalRing
variable {W : Hall}

theorem choose_gate (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (dim : M.d = 2*a) :
    ∀ᶠ n : ℕ in atTop, ∃ (D : Hall) (f : Pass D W) (j : MovingJet (M.baseChange f.ψ) n)
      (h : (ambient (M.baseChange f.ψ)).X.Raw), f.Pointed ∧ Function.Injective D.a ∧
      j.L.Reg h ∧ Nonempty (Configuration (M.baseChange f.ψ) a h) := by
  let : Algebra ℚ W.A := ((algebraMap W.E W.A).comp (algebraMap ℚ W.E)).toAlgebra
  have : Infinite W.A := Infinite.of_injective (algebraMap W.E W.A) (algebraMap W.E W.A).injective
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have hd := marker_snc M (Sp.map ((algebraMap W.E W.A).comp (algebraMap ℚ W.E)))
  have := hd.finite
  obtain ⟨ι,fin,e,i,he,h⟩ := chart_full M
  let L := e.lineMap (PSpace.O1 ι)
  have ha : L.IsVeryAmple (ambient M).π := ⟨ι,fin,e,inferInstance,.refl _⟩
  let b := e.rawMap (PSpace.X i)
  have hw : L.Reg b := (PSpace.reg_X i).pull e
  have hu (z) : IsUnit (b z) ↔ z ∈ range (enter M).hom := by
    unfold b
    rw [isUnit_rawMap,PSpace.isUnit_X,h]

  filter_upwards [gate_open M dim ha,eventually_ge_atTop 2] with n ok hn
  obtain ⟨h,g,I,U,ne,rh,rg,hI,good⟩ := ok
  obtain ⟨D,f,pt,faith,inside⟩ := open_pass inj ne
  let p := cylinderMap M f.ψ
  have sq := cylinder_square M f.ψ
  obtain ⟨conf,ht⟩ := good f.ψ inside
  have amp := ha.pow (show 0 < n by omega)
  let j : MovingJet (M.baseChange f.ψ) n := {
    two := hn
    L := p.lineMap (L^n)
    w := p.rawMap (b^n)
    g := p.rawMap g
    I := I.comap p
    ample := amp.baseChange sq
    section_w := (hw.pow n).pull p
    section_g := rg.pull p
    power := by
      refine ⟨p.rawMap b,map_pow _ _ _,fun z => ?_⟩
      rw [isUnit_rawMap,hu]
      exact in_cylinder M f.ψ z
    stalk := stalk_section p hI
    transverse := transport_markers f.ψ I ht }
  exact ⟨D,f,j,_,pt,faith,rh.pull p,conf⟩

#print axioms choose_gate
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
