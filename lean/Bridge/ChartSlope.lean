module
public import Bridge.ChartPatch
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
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


theorem slope (z : (R₁).X) :
    (f₁).Chart z (fun _ : Unit => (t₁) z) :=
  (Params.chart _).baseChange (prod_pb Y (A₁)).flip

def linear (Y : SchFT ℂ) (g b : Y.X.Raw) : (Y.prod (Params Unit ℂ)).X.Raw :=
  (Y.fst _).hom.rawMap g + (Y.snd _).hom.rawMap (Params.x ℂ ()) * (Y.fst _).hom.rawMap b

theorem linear_reg {L : Y.X.Line} {g b : Y.X.Raw} (hg : L.Reg g) (hb : L.Reg b) :
    ((f₁).lineMap L).Reg (linear Y g b) :=
  fun x => (hg.pull (f₁) x).add ((hb.pull (f₁) x).left_mul'
    ((Params.reg_x ℂ ()).map (Y.snd (A₁)).hom _ trivial))

theorem slope_coord [Smooth Y.π] (g b : Y.X.Raw)
    (z : (R₁).X) (hb : IsUnit (((f₁).rawMap b) z)) :
    (R₁).π.Coord z (fun _ : Unit => linear Y g b z) := by
  let x := ((R₁).X.ptOs z).map (residue ((R₁).X.Os z))
  have e : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
  rw [← e] at hb ⊢
  have h := (slope (Y := Y) x.support).coord
  refine Coord.postcomp (f := f₁) ?_ (Y.π.smoothAt ((f₁) x.support))
  apply (h.smoothAt.coord_unit_iff x _).mpr
  intro bad
  apply h.not_critical (fun _ : Unit => t₁) ()
  intro v
  have hv := bad v
  rw [linear,Tangent.raw_add,Tangent.raw_mul,Tangent.raw_base,Tangent.raw_base,
    zero_add,mul_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left ((x.eval_ne_zero_iff _).mpr hb)

#print axioms slope_coord
#print axioms linear_reg
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
