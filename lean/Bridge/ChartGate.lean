module
public import Bridge.GateChoice
public import Bridge.ChartCoeffs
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

open Disk.Arc
theorem choose_coefficients (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (dim : M.d = 2*a) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ∃ (D : Hall) (_ : Algebra ℚ D.A) (f : Pass D W) (j : MovingJet (M.baseChange f.ψ) n)
      (σ : Type) (_ : Fintype σ) (d : Option σ → (ambient (M.baseChange f.ψ)).X.Raw)
      (A B C : Data σ D.A), f.Pointed ∧ Function.Injective D.a ∧
      Chart.System _ j.L d ∧ linearSection _ d A = j.w ∧ linearSection _ d B = j.g ∧
      linearSection _ d C = d none ∧ Nonempty (Configuration (M.baseChange f.ψ) a (d none)) := by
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

  filter_upwards [gate_open M dim ha,eventually_ge_atTop 2] with n ok hn even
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
  let alg : Algebra ℚ D.A := ((algebraMap D.E D.A).comp (algebraMap ℚ D.E)).toAlgebra
  obtain ⟨k,hk⟩ := even
  have half := (ha.pow (show 0 < k by omega)).baseChange sq
  have eq : j.L = p.lineMap (L^k) ^ 2 := by
    change p.lineMap (L^n) = _
    rw [hk,pow_add,map_mul,pow_two]
  obtain ⟨σ,ft,d,A,B,C,u,x,y,z,t⟩ :=
    Chart.system_of_square half eq j.section_w j.section_g (rh.pull p)
  exact ⟨D,alg,f,j,σ,ft,d,A,B,C,pt,faith,u,x,y,z.trans t.symm,t.symm ▸ conf⟩

#print axioms choose_coefficients
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
