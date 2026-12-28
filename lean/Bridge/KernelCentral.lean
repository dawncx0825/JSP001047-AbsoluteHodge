module
public import Bridge.KernelSlope
public import Bridge.RelativeStratum
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
/-! Smoothness of the entire moving hypersurface outside the moving
boundary, including over t = 0 where the central member is nonreduced. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData Scheme.pt IsLocalRing
open MumfordTate.M.Cultivation Polynomial
set_option maxHeartbeats 2000000

variable {R : Type} [CommRing R] {Y : SchFT R}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw}
    {I : (family Y).X.IdealSheafData}

theorem high_jet {S T : Scheme.{0}} {f : T ⟶ S} {K : Type} [Field K]
    {x : T.pt K} (v : f.Tangent x) {w : T.Raw} {n : ℕ} (hn : 2 ≤ n)
    (hw : ¬ IsUnit ((w ^ n : T.Raw) x.support)) : v.dualPt.eval (w ^ n) = 0 := by
  rw [Pi.pow_apply,isUnit_pow_iff (show n ≠ 0 by omega)] at hw
  have hm : (w ^ n : T.Raw) x.support ∈ RingHom.ker x.evalOs ^ 2 := by
    rw [x.ker_evalOs_eq_maximalIdeal,Pi.pow_apply]
    exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hw n)
  have ev : x.eval (w ^ n) = 0 := Ideal.pow_le_self (by decide : 2 ≠ 0) hm
  rw [Tangent.eval_dualPt,ev,critical_of_mem_sq f hm v]
  rfl

abbrev line (R : Type) [CommRing R] : Sp R[X] ⟶ Sp R := Sp.map C

theorem central [Smooth Y.π] [IsLocallyNoetherian (family Y).X]
    {n : ℕ} (hn : 2 ≤ n) (hb : ∃ a : Y.X.Raw, b = a ^ n)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (z : (family Y).X) (hz : ¬ IsUnit (time Y z))
    (hu : IsUnit (slope Y b g h u z)) (hw : ¬ IsUnit (equation Y b g h u z)) :
    ((family Y).π ≫ line R).SNCAt z (fun _ : Unit => I) := by
  have nx : ¬ IsUnit ((projY Y).rawMap b z) := by
    intro hf
    rw [factor,Pi.add_apply,Pi.mul_apply] at hw
    have a := isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (((projY Y).rawMap b z + time Y z * slope Y b g h u z)
        + -(time Y z * slope Y b g h u z)) from by rw [add_neg_cancel_right]; exact hf)
    exact a.elim hw (fun ht => hz (isUnit_of_mul_isUnit_left (by simpa using ht.neg :
      IsUnit (time Y z * slope Y b g h u z))))
  let x := ((family Y).X.ptOs z).map (residue ((family Y).X.Os z))
  have eq : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
  rw [← eq] at nx hu ⊢
  have : Smooth (family Y).π := MorphismProperty.of_isPullback
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  have sn := (Sp.snc_polynomial (X : R[X]) separable_X).precomp (family Y).π
  refine Seed.sncAt_sameJet x (sn.sncAt _) (fun _ =>
    .inr ⟨time Y * slope Y b g h u,equation Y b g h u,?_,e _,?_⟩)
  · rw [Pi.mul_apply,Ideal.span_singleton_mul_right_unit hu,
      Scheme.IdealSheafData.stalk_comap,Sp.stalk_ideal,Ideal.map_span,
      Set.image_singleton,Ideal.map_span,Set.image_singleton]
    rfl
  · intro v
    obtain ⟨a,rfl⟩ := hb
    rw [map_pow] at nx
    rw [factor,map_add,map_pow (projY Y).rawMap,high_jet v hn nx,zero_add]

theorem central_smooth [Smooth Y.π] [IsLocallyNoetherian (family Y).X]
    {n d : ℕ} (hn : 2 ≤ n) (hb : ∃ a : Y.X.Raw, b = a ^ n)
    (dim : ∀ z, Y.π.rdim z = d+1)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (z : (total I).X) (hz : ¬ IsUnit (time Y (incl I z)))
    (hu : IsUnit (slope Y b g h u (incl I z))) :
    ((total I).π ≫ line R).SmoothAt z ∧ ((total I).π ≫ line R).rdim z = d+1 := by
  have hw : incl I z ∈ I.support := by
    have sub : ∀ x ∈ range (incl I), x ∈ I.support := by
      intro x hx
      change x ∈ (I.support : Set _)
      rw [← (family Y).ker_closedImm I,support_ker]
      exact subset_closure hx
    exact sub _ (mem_range_self ..)
  have hw' : ¬ IsUnit (equation Y b g h u (incl I z)) := by
    rw [mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top] at hw
    exact hw
  have sn := central hn hb e _ hz hu hw'
  have hk : (incl I).ker = ⨆ _j : Unit, I := by
    rw [iSup_const]
    exact (family Y).ker_closedImm I
  have inj : Function.Injective (fun _ : Unit => ()) := Function.injective_of_subsingleton _
  rw [← ((family Y).closedImm I).over,Category.assoc]
  refine ⟨(sn.stratum_range inj (m := fun _ : Empty => ())
    (Function.injective_of_subsingleton _) (by simp) hk).smoothAt,?_⟩
  have hd := sn.rdim_stratum_range inj hk
  have : Smooth (family Y).π := MorphismProperty.of_isPullback
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  have : Smooth (line R) := smooth_iff_forall_smoothAt.mpr fun x => (Sp.chart_polynomial x).smoothAt
  have eq : ((family Y).π ≫ line R).rdim (incl I z) = d+1+1 := by
    rw [rdim_comp,rdim_baseChange (Y.cart (Sp.map Polynomial.C)).pb,dim]
    exact congrArg _ ((Sp.chart_polynomial _).rdim.trans (by simp))
  rw [eq] at hd
  simpa using hd.symm

#print axioms central_smooth
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
