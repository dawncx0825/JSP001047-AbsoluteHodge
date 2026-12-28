module
public import Bridge.SeedTransverse

/-! Interpolate a prescribed first jet and a prescribed section at one.
The last term may vary over the parameter base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
open Scheme.Hom IsLocalRing LineBundle

variable {Y T S : Scheme.{0}} (p : T ⟶ Y) (t : T.Raw) (b g h : Y.Raw) (u : T.Raw)

def arc : T.Raw :=
  p.rawMap b + t * p.rawMap g + t^2 * (p.rawMap (h - b - g) + (t - 1) * u)

theorem arc_reg {L : Y.Line} (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (ht : T.RegOn Set.univ t) (hu : (p.lineMap L).Reg u) :
    (p.lineMap L).Reg (arc p t b g h u) := by
  have a : (p.lineMap L).Reg ((t-(1 : T.Raw))*u) :=
    fun z => (hu z).left_mul' ((T.regAtSubring z).sub_mem (ht z trivial)
      (T.regAtSubring z).one_mem)
  have r := (((hh.sub hb).sub hg).pull p).add a
  exact ((hb.pull p).add (fun z => (hg.pull p z).left_mul' (ht z trivial))).add
    (fun z => (r z).left_mul' ((T.regAtSubring z).pow_mem (ht z trivial) 2))

theorem arc_zero (q : S ⟶ T) (hq : q.rawMap t = 0) :
    q.rawMap (arc p t b g h u) = (q ≫ p).rawMap b := by
  rw [arc,map_add,map_add,map_mul,map_mul,map_pow,hq]
  simp only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,comp_rawMap,RingHom.comp_apply]

theorem arc_one (q : S ⟶ T) (hq : q.rawMap t = 1) :
    q.rawMap (arc p t b g h u) = (q ≫ p).rawMap h := by
  simp only [arc,map_add,map_mul,map_sub,map_pow,map_one,hq,sub_self,
    zero_mul,one_mul,one_pow,add_zero,comp_rawMap,RingHom.comp_apply]
  abel

theorem arc_jet (q : S ⟶ T) (hq : q.rawMap t ^ 2 = 0) :
    q.rawMap (arc p t b g h u) = (q ≫ p).rawMap b + q.rawMap t * (q ≫ p).rawMap g := by
  simp only [arc,map_add,map_mul,map_pow,hq,zero_mul,add_zero,comp_rawMap,RingHom.comp_apply]

#print axioms arc_reg
#print axioms arc_zero
#print axioms arc_one
#print axioms arc_jet
end Pencil
end AbsoluteHodge.Bridge.Affine
