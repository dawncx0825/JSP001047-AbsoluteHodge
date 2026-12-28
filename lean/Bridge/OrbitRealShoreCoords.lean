module
public import Bridge.OrbitRealShoreDisk

/-! Evaluation on the ramified disk, its zero section, and the punctured subchart are compatible with the marked parameter. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (e : ℕ+)

theorem open_cont (a : (rootChart T e).R) :
    Continuous (fun x => openPt T e x a) := by
  refine family_poly_localize (Submonoid.powers (rootChart T e).d) (openPt T e) Continuous
    (fun _ _ => Continuous.add) (fun _ _ => Continuous.mul)
    (fun _ _ => Continuous.div) (fun b => ?_) ?_ a
  · rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp only [openPt, Tab.ptHom_base, Sol.coe_toRingHom]
    exact (Sol.continuous_apply b).comp (H.loc.continuous.comp (continuous_fst.comp continuous_subtype_val))
  · change Continuous (fun x => openPt T e x (rootChart T e).w)
    simp only [openPt, Tab.ptHom_w]
    fun_prop

theorem punct_cont (a : (rootChart T e).L) : Continuous (fun x => punctPt T e x a) := by
  refine family_localize (Submonoid.powers (rootChart T e).w) (punctPt T e) Continuous
    (fun _ _ => Continuous.div) (fun b => ?_) a
  refine ((open_cont T e b).comp (top_cont e)).congr (fun x => ?_)
  exact (Tab.ptHomL_R (rootChart T e) (H.loc (base x)).toRingHom (q (x.val.2 / (e:ℕ)))
    (open_ok T e (rootTop e x)) (isUnit_iff_ne_zero.mpr (q_ne _)) b).symm

def atZero : (rootChart T e).R →+* H.A :=
  (rootChart T e).ptHom (.id H.A) 0 ((rootChart T e).clear_zero _)

theorem open_zero (s : H.Mark) :
    (H.loc s).toRingHom.comp (atZero T e) = openPt T e (rootZero T e s) := by
  apply Tab.extR
  · intro a
    simp only [RingHom.comp_apply,atZero,openPt,Tab.ptHom_base]
    rfl
  · simp only [RingHom.comp_apply,atZero,openPt,Tab.ptHom_w,map_zero]
    rfl

theorem punct_edge (x : C.sky) :
    (punctPt T e x).comp (enter T e) = (C.W.loc (edge T x)).toRingHom := by
  apply C.hom_ext
  · intro a
    simp only [RingHom.comp_apply,enter,PuncturedLineData.toTab_base,Tab.toPow_base,
      punctPt]
    erw [Tab.ptHomL_base]
    exact (DFunLike.congr_fun (T.base _ _ x.property) a).symm
  · rw [RingHom.comp_apply,enter,RingHom.comp_apply,PuncturedLineData.toTab_w,map_zero,
      add_zero,Tab.toPow_z,map_pow,punctPt]
    erw [Tab.ptHomL_z,q_div_pow]
    exact (T.w _ _ x.property).symm

end AbsoluteHodge.Bridge.Disk.Shore
