module
public import Bridge.RelativeBranch

/-! Lift the power map on a connected family of sectors. The covering
argument follows MarkedSystems/Puiseux/Mobius.lean, with q(z*r)=q(z)^r. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Disk.Layers.Front Topology
variable {W H : Hall} {C : Cage W} {D : Cage H} {F : Pass H W} {r : ℕ}

def Follows (S : D.TangentialMarking) (T : C.TangentialMarking)
    (F : Pass H W) (r : ℕ) (k : Pass D.W C.W) : Prop :=
  ∀ x : H.Mark, ∀ᶠ z in comap Complex.im atTop,
    D.Good x z ∧ C.Good (F.lift x) (z*r) ∧
    k.lift (S.atZ x z) = T.atZ (F.lift x) (z*r)

theorem Branch.sectors {g : Hom D.W C.W} (b : Branch D C F r g)
    (hr : r ≠ 0) (S : D.TangentialMarking) (T : C.TangentialMarking) :
    ∃ k : Pass D.W C.W, k.toHom = g ∧ Follows S T F r k := by
  let rad x := min (D.r (H.loc x)) (min 1 (C.r (W.loc (F.lift x))))
  have cr : Continuous rad := by unfold rad; fun_prop
  have pr x : 0 < rad x := lt_min (D.r_pos S.cusp _) (lt_min zero_lt_one (C.r_pos T.cusp _))
  let U := {p : H.Mark × ℂ | p.2 ∈ sector (rad p.1)}
  have : SimplyConnectedSpace U := simplyConnected_sectors cr pr
  have hu (p : U) : ‖q p.val.2‖ < rad p.val.1 := p.2
  let i (p : U) : D.sky := ⟨p.val,(lt_min_iff.mp (hu p)).1⟩
  have small (p : U) : C.Good (F.lift p.val.1) (p.val.2*r) := by
    obtain ⟨a,c⟩ := lt_min_iff.mp (lt_min_iff.mp (hu p)).2
    rw [Cage.Good,q_mul_nat,norm_pow]
    exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) a.le hr) c
  let j (p : U) : C.sky := ⟨(F.lift p.val.1,p.val.2*r),small p⟩
  have ci : Continuous i := by unfold i; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have eq (p : U) :
      g.pt (D.W.loc (S.onSky (i p))) = C.W.loc (T.onSky (j p)) := by
    rw [T.loc_onSky,S.loc_onSky]
    apply C.pt_ext
    · have base (x : D.W.Pt) : C.baseHom.pt (g.pt x) = F.pt (D.baseHom.pt x) :=
        congrArg (fun h => h.pt x) b.base
      simp [base,Cage.skyPt,i,j]
    · have pow (x : D.W.Pt) : g.pt x C.w = (x D.w)^r :=
        (congrArg x b.power).trans (map_pow x _ _)
      simp [pow,Cage.skyPt,i,j,q_mul_nat]
  obtain ⟨p⟩ := (inferInstance : Nonempty U)
  obtain ⟨k,e,he⟩ := g.through _ _ (eq p)
  subst g
  have same : k.lift ∘ S.onSky ∘ i = T.onSky ∘ j :=
    C.W.covering.eq_of_comp_eq
      (k.lift.continuous.comp (S.onSky.continuous.comp ci)) (T.onSky.continuous.comp cj)
      (funext fun p => (k.loc_lift _).trans (eq p)) p he
  refine ⟨k,rfl,fun x => ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (threshold (rad x)))] with z hz
  let t : U := ⟨(x,z),(mem_sector_iff (pr x) z).mpr hz⟩
  exact ⟨(i t).2,small t,congrFun same t⟩

#print axioms Branch.sectors
end AbsoluteHodge.Bridge.Affine.Pencil
