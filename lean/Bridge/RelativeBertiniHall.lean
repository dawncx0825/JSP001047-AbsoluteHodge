module
public import Bridge.RelativeJet
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Relative transverse direction for the actual marked cylinder. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems
variable {W : Hall}

theorem moving_jet (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ Function.Injective D.a ∧
      Nonempty (MovingJet (M.baseChange f.ψ) n) := by
  have : Infinite W.A := Infinite.of_injective (algebraMap W.E W.A) (algebraMap W.E W.A).injective
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have hd := marker_snc M (Sp.map ((algebraMap W.E W.A).comp (algebraMap ℚ W.E)))
  have := hd.finite
  obtain ⟨ι,fin,e,i,he,h⟩ := chart_full M
  let L := e.lineMap (PSpace.O1 ι)
  have ha : L.IsVeryAmple (ambient M).π := ⟨ι,fin,e,inferInstance,.refl _⟩
  let a := e.rawMap (PSpace.X i)
  have hw : L.Reg a := (PSpace.reg_X i).pull e
  have hu (z) : IsUnit (a z) ↔ z ∈ range (enter M).hom := by
    unfold a
    rw [isUnit_rawMap,PSpace.isUnit_X,h]
  have amp := ha.pow (show 0 < n by omega)
  obtain ⟨g,I,U,rg,hI,ne,good⟩ := bertini_open (ambient M) hd amp
  obtain ⟨D,f,pt,faith,inside⟩ := open_pass inj ne
  let p := cylinderMap M f.ψ
  have sq := cylinder_square M f.ψ
  have ht := snc_over_open sq U good inside
  refine ⟨D,f,pt,faith,⟨{
    two := hn
    L := p.lineMap (L^n)
    w := p.rawMap (a^n)
    g := p.rawMap g
    I := I.comap p
    ample := amp.baseChange sq
    section_w := (hw.pow n).pull p
    section_g := rg.pull p
    power := ?_
    stalk := stalk_section p hI
    transverse := transport_markers f.ψ I ht }⟩⟩
  refine ⟨p.rawMap a,map_pow _ _ _,fun z => ?_⟩
  rw [isUnit_rawMap,hu]
  exact in_cylinder M f.ψ z

theorem relative_jet (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ Function.Injective D.a ∧
      HasJet (M.baseChange f.ψ) n := by
  obtain ⟨D,f,pt,hi,⟨j⟩⟩ := moving_jet inj M n hn
  exact ⟨D,f,pt,hi,j.hasJet⟩

#print axioms moving_jet
#print axioms relative_jet
end AbsoluteHodge.Bridge.Affine.Pencil
