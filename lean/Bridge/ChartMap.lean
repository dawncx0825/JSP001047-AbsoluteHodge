module
public import Bridge.ChartDomain
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open Scheme.IdealSheafData

theorem not_at_cut {g : Y.X.Raw} {I : Y.X.IdealSheafData}
    (sn : Y.π.SNC (fun _ : Unit => I)) (st : ∀ y, I.stalk y = Ideal.span {g y})
    (x : Y.ratPt) (hx : x.val.eval g = 0) :
    ¬ Y.π.Critical x.val g := by
  have m : x.val.support ∈ I.support := by
    rw [mem_support_iff_stalk_ne_top,st,ne_eq,Ideal.span_singleton_eq_top,
      ← eval_ne_zero_iff]
    exact not_not.mpr hx
  have hc : Y.π.Coord x.val.support (fun _ : Unit => g x.val.support) := by
    apply (sn.sncAt _).coord_of_span (e := id) Function.injective_id
    · simpa using m
    · simp [st]
  have := sn.smooth
  exact ((Y.π.smoothAt _).coord_unit_iff x.val g).mp hc

variable {d : Option ι → X.X.Raw} (S : System X L d)
  (b : Y.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z)))
local notation "p₁" => perturb S b hb

theorem identity (v : ι → ℂ) (t : ℂ) :
    ((p₁).fiber v + Y.π.spCoord (-t)) * - b.rawMap (d none) =
      ∑ i, Y.π.spCoord (component (v,t) i) * b.rawMap (d i) := by
  have hu : b.rawMap (X.X.rinv (d none)) * b.rawMap (d none) = 1 := by
    rw [rawMap_rinv,mul_comm]
    exact funext fun z => Scheme.mul_rinv ((b.isUnit_rawMap ..).mpr (hb z))
  rw [Fintype.sum_option,add_mul,add_comm]
  congr 1
  · simp [component]
  simp only [Perturbation.fiber,perturb,zero_add,linCombo,Finset.sum_mul,map_mul,map_neg,component]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,mul_assoc,neg_mul_neg,hu,mul_one]

#print axioms identity
#print axioms not_at_cut
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
