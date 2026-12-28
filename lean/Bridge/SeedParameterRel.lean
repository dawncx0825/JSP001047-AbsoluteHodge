module
public import Bridge.SeedArcRel

/-! The interpolating section on the relative polynomial line. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
open Scheme.Hom IsLocalRing LineBundle

open Polynomial
variable {R : Type} [CommRing R] (Y : SchFT R)

abbrev family := Y.baseChange (Sp.map (C : R →+* R[X]))
abbrev projY := (Y.cart (Sp.map (C : R →+* R[X]))).hom
abbrev time := (family Y).π.spCoord X

lemma section_comm (a : R) :
    𝟙 Y.X ≫ Y.π = (Y.π ≫ Sp.map (evalRingHom a)) ≫ Sp.map (C : R →+* R[X]) := by
  have e : (evalRingHom a).comp C = RingHom.id R := RingHom.ext fun x => eval_C
  rw [Category.id_comp,Category.assoc,← Sp.map_comp,e,Sp.map_id,Category.comp_id]

def sectionAt (a : R) : Y.X ⟶ (family Y).X :=
  (Y.cart (Sp.map (C : R →+* R[X]))).pb.lift _ _ (section_comm Y a)

lemma section_proj (a : R) : sectionAt Y a ≫ projY Y = 𝟙 _ :=
  (Y.cart (Sp.map (C : R →+* R[X]))).pb.lift_fst ..

lemma section_time (a : R) : (sectionAt Y a).rawMap (time Y) = Y.π.spCoord a := by
  have eq : sectionAt Y a ≫ (family Y).π = Y.π ≫ Sp.map (evalRingHom a) :=
    (Y.cart (Sp.map (C : R →+* R[X]))).pb.lift_snd ..
  rw [time, ← comp_spCoord,eq,spCoord_comp_map,coe_evalRingHom,eval_X]

abbrev equation (b g h : Y.X.Raw) (u : (family Y).X.Raw) :=
  arc (projY Y) (time Y) b g h u

variable (b g h : Y.X.Raw) (u : (family Y).X.Raw)

theorem equation_reg {L : Y.X.Line} (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (hu : ((projY Y).lineMap L).Reg u) :
    ((projY Y).lineMap L).Reg (equation Y b g h u) :=
  arc_reg _ _ _ _ _ _ hb hg hh (fun _ _ => regAt_spCoord ..) hu

theorem equation_zero : (sectionAt Y 0).rawMap (equation Y b g h u) = b := by
  have ht : (sectionAt Y 0).rawMap (time Y) = 0 := by rw [section_time,map_zero]
  rw [equation,arc_zero _ _ _ _ _ _ _ ht,section_proj,id_rawMap,RingHom.id_apply]

theorem equation_one : (sectionAt Y 1).rawMap (equation Y b g h u) = h := by
  have ht : (sectionAt Y 1).rawMap (time Y) = 1 := by rw [section_time,map_one]
  rw [equation,arc_one _ _ _ _ _ _ _ ht,section_proj,id_rawMap,RingHom.id_apply]

#print axioms equation_reg
#print axioms equation_zero
#print axioms equation_one
end Pencil
end AbsoluteHodge.Bridge.Affine
