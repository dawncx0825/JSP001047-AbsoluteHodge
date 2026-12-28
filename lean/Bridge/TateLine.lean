module
public import Bridge.TateDuality
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-! Apply projective duality in degree zero. The constant class on a
pointed curve supplies the Tate subquotient in degree two. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Groups
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
open Disk AbsoluteHodge.Bridge.Affine
variable {W : Hall}

theorem dual_unit (W : Hall) : (line W 0).SQ (line W 0).dual := by
  let U := line W 0
  have ar (s t : W.Mark) (r : W.Route (W.loc s) (W.loc t)) : U.tr s t r = 1 := by
    change scalarPadic Unit (W.chi 2 r ^ (0:ℤ)) = 1
    rw [zpow_zero,map_one]
  have f (s : W.Mark) : U.fiber s = MHS.unit := by
    change MHS.step Unit (-0) = MHS.step Unit 0
    rw [neg_zero]
  let g : U.Map U.dual := {
    β := 1
    ar := fun s t r => by
      change (glDual (U.tr s t r)).val * _ = _
      rw [ar,map_one]
      simp
    morph := fun s => isHom_of_intertwine _ fun u => by
      rw [HodgeSystem.dual_fiber,f,MHS.dual_action,MHS.unit_action,map_one]
      simp }
  have hg : g.Mono := by
    intro x y e
    simpa only [g,one_mulVec] using e
  exact hg.sq

theorem remove_twist {I : Type} [Fintype I] [DecidableEq I] {M : HodgeSystem 2 W I}
    (h : (line W 0).SQ (M.tensor (line W 1))) : (line W (-1)).SQ M := by
  have t := (prepend (line W (-1))).trans (h.tensor (HodgeSystem.SQ.refl _))
  have e : ((M.tensor (line W 1)).tensor (line W (-1))).SQ (M.tensor (line W 0)) := by
    simpa only [add_neg_cancel] using collapse M 1 (-1)
  exact (t.trans e).trans ((HodgeSystem.ReindexedSystem.swap _ _).mono.sq.trans
    (HodgeSystem.ReindexedSystem.unit M).mono.sq)

theorem curve_tate (inj : Function.Injective W.a) (S : SchFT W.A)
    (hs : Smooth S.π) (hp : IsProjective S.π)
    (hd : ∀ x, S.π.rdim x = 1) (y : S.pt (W.seat (W.loc W.zero))) :
    Generator W 2 := by
  let Y := SnPair.compact S
  have hc : Compatible (Cell.single S) := Compatible.single Y
  have u := unit_of_point hc y (unit_any W)
  obtain ⟨l,m,A,r⟩ := chooseRail W 2 (Cell.single S) 0 hc
  obtain ⟨e,n,M,t⟩ := chooseRail W 2 (Cell.single S) 2 hc
  have a := u.2 l m A r
  have ne : Nonempty (Fin l) := by
    by_contra! empty
    have : IsEmpty (Fin l) := empty
    have hs₀ := (m.b W.zero).equivFun.injective.subsingleton
    have hpt := (Cell.singleB (W.seat (W.loc W.zero)) ℚ 0 S).symm.injective.subsingleton
    have eq := hpt.elim (Betti.constClass _ (1:ℚ)) (Betti.constClass _ 0)
    have hval := congrArg (fun z => Betti.value y z) eq
    rw [Betti.value_constClass,Betti.value_constClass] at hval
    exact one_ne_zero hval
  have pair := projective_duality W inj S hs hp 1 hd 0 l m A r e n M t
  have v := pair.dual_sq inj
  have sq : (line W 0).SQ (M.tensor (line W 1)) :=
    (dual_unit W).trans ((a.trans (append A)).dual.trans v)
  exact ⟨Y,⟨1,hd⟩,u,smaller (Piece.of_rail hc t) (remove_twist sq)⟩

theorem degree_two : DegreeTwo := by
  intro K _
  let W := numberPoint K
  let X := QP.ps W.A (Option Unit)
  have pr : X.Proj := QP.ps_proj ..
  have d : X.Dim 1 := by simpa using QP.ps_dim W.A (Option Unit)
  let r := (W.loc W.zero).toRingHom
  let y : X.space.pt r := (QP.affineIncl W.A Unit).hom.app r (fun _ => (0:ℂ))
  exact curve_tate (W := W) (algebraMap K ℂ).injective (asSFT X) X.smooth
    (asSFT_projective X pr)
    ((Scheme.Hom.smoothOfRelativeDimension_iff_rdim (f := (asSFT X).π) (n := 1)).mp d).2
    (asSFTPt X r y)

theorem product_spreading_proved : ProductSpreading := product_spreading degree_two

theorem absolute_of_affine_cusp (c : AffineCusp) : JSP001047 :=
  absolute_of_degree_two degree_two c

#print axioms degree_two
#print axioms product_spreading_proved
#print axioms absolute_of_affine_cusp
#check absolute_of_affine_cusp
end AbsoluteHodge.Bridge.RankTest.Tate
