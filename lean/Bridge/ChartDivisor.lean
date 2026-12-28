module
public import Bridge.ChartThom
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 1400000
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())

set_option backward.isDefEq.respectTransparency false

theorem cut_pair {m : ℕ} [IsProper Y.π] (dim : ∀ y, Y.π.rdim y = m+1)
    (D J : Y.X.IdealSheafData) (sn : Y.π.SNC (two D J)) :
    PDPair ((Y.closedSub D).closedImm (J.comap (Y.closedImm D).hom))
      ((Y.closedSub D).openImm (J.comap (Y.closedImm D).hom).support.compl) m := by
  let i := Y.closedImm D
  let E := J.comap i.hom
  let j := (Y.closedSub D).openImm E.support.compl
  have one : Y.π.SNC (fun _ : Unit => D) := sn.restrict (Option.some_injective _)
  have h := divisor Y D one
  have sm := h.smooth_closed
  have pr : IsProper (Y.closedSub D).π := by rw [← i.over]; infer_instance
  refine ⟨truePair_closedImm _ _,pr,?_,?_⟩
  · rw [← j.over];infer_instance
  · intro z
    rw [← j.over,rdim_comp,rdim_of_etale,zero_add]
    exact Nat.add_right_cancel ((h.codim (j.hom z)).symm.trans (dim _))

theorem affine_cut [IsProper Y.π] {L : Y.X.Line} (amp : L.IsVeryAmple Y.π)
    {g : Y.X.Raw} (r : L.Reg g) {J : Y.X.IdealSheafData}
    (st : ∀ z, J.stalk z = Ideal.span {g z}) (D : Y.X.IdealSheafData) :
    IsAffine ((Y.closedSub D).openSub (J.comap (Y.closedImm D).hom).support.compl).X := by
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have h : IsAffineOpen J.support.compl := by
    have t : (Y.closedImm J).hom.IsHypersurface g :=
      ⟨inferInstance,by rw [ker_closedImm];exact st⟩
    have e := t.compl
    rw [ker_closedImm] at e
    rw [e]; exact amp.isAmple.isAffineOpen Y.π r
  change IsAffineOpen _
  rw [support_comap]
  exact h.preimage _

#print axioms cut_pair
#print axioms affine_cut
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
