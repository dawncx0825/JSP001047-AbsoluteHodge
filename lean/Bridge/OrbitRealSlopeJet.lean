module
public import Bridge.OrbitRealSlope
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed

/-! At the central fiber away from the base locus, the ambient
equation has the same first jet as the parameter times a unit.
Thus the total space is smooth of the expected dimension there. -/
@[expose] public noncomputable section
set_option maxHeartbeats 730000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt IsLocalRing
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti LineBundle

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    {c : Bubble σ} (j : Arc.BoundaryJet c)

abbrev line : Sp ℚ[X] ⟶ Sp ℚ := Sp.map C

abbrev stage (F : Farm) : Cusp.Space F.X ⟶ Sp ℚ := prod.snd ≫ line

theorem central_boundary {x : Cusp.Space F.X} (hz : ¬ IsUnit (param F X x))
    (hu : IsUnit (slope A j x)) (hw : ¬IsUnit (naive A c x)) :
    (prod.fst : Cusp.Space F.X ⟶ _) x ∉ F.U := by
  rw [slope_eq,Pi.add_apply,Pi.mul_apply,Pi.mul_apply] at hu
  have hq := isUnit_of_mul_isUnit_left ((isUnit_or_isUnit_of_isUnit_add hu).resolve_right
    (fun a => hz (isUnit_of_mul_isUnit_left a)))
  intro hm
  have hb : IsUnit (lift F A.b x) := (isUnit_rawMap ..).mpr ((A.unit_b _).mpr hm)
  rw [naive_eq A j,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply] at hw
  have a := isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (param F X x * slope A j x + -(param F X x * slope A j x -
      param F j.q x * lift F A.b x)) from by rw [← sub_eq_add_neg,sub_sub_cancel];exact hq.mul hb)
  exact a.elim (fun b => hz (isUnit_of_mul_isUnit_left b))
    (fun b => hw (by simpa only [neg_neg] using b.neg))

theorem central_snc {Y : Scheme.{0}} {i : Y ⟶ Cusp.Space F.X}
    (hi : i.IsHypersurface (naive A c))
    [IsLocallyNoetherian (Cusp.Space F.X)] {x : Cusp.Space F.X}
    (hz : ¬ IsUnit (param F X x)) (hu : IsUnit (slope A j x))
    (hw : ¬IsUnit (naive A c x)) :
    (stage F).SNCAt x (fun _ : Unit => i.ker) := by
  have bx := central_boundary j hz hu hw
  let a := ((Cusp.Space F.X).ptOs x).map (residue _)
  have e : a.support = x := (Scheme.pt.support_map ..).trans (support_ptOs _)
  rw [← e] at hu bx ⊢
  have : Smooth (prod.snd : Cusp.Space F.X ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π line) inferInstance
  have snc := (Sp.snc_polynomial (X : ℚ[X]) separable_X).precomp
    (prod.snd : Cusp.Space F.X ⟶ _)
  refine Seed.sncAt_sameJet a (snc.sncAt _) (fun _ =>
    .inr ⟨param F X * slope A j,naive A c,?_,hi.stalk _,?_⟩)
  · rw [Pi.mul_apply,Ideal.span_singleton_mul_right_unit hu,
      Scheme.IdealSheafData.stalk_comap,Sp.stalk_ideal,Ideal.map_span,
      Set.image_singleton,Ideal.map_span,Set.image_singleton]
    rfl
  · intro v
    rw [naive_eq A j,map_sub,map_mul _ (param F j.q),lift,
      Seed.jet_high A.high_b prod.fst bx v,mul_zero,sub_zero]

theorem central_smooth {Y : Scheme.{0}} {i : Y ⟶ Cusp.Space F.X}
    (hi : i.IsHypersurface (naive A c))
    [IsLocallyNoetherian (Cusp.Space F.X)] {y : Y}
    (hz : ¬ IsUnit (param F X (i y))) (hu : IsUnit (slope A j (i y))) :
    (i ≫ stage F).SmoothAt y ∧ (i ≫ stage F).rdim y = F.r + 1 := by
  have snc := central_snc j hi hz hu ((hi.mem_range_iff _).mp ⟨y,rfl⟩)
  have := hi.closed
  have hk : i.ker = ⨆ _j : Unit, i.ker := iSup_const.symm
  have inj : Function.Injective (fun _ : Unit => ()) := Function.injective_of_subsingleton _
  refine ⟨(snc.stratum_range inj (m := fun _ : Empty => ())
    (Function.injective_of_subsingleton _) (by simp) hk).smoothAt,?_⟩
  have hd := snc.rdim_stratum_range inj hk
  have : Smooth (prod.snd : Cusp.Space F.X ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π line) inferInstance
  have : Smooth line := smooth_iff_forall_smoothAt.mpr fun z => (Sp.chart_polynomial z).smoothAt
  have eq : (stage F).rdim (i y) = F.r+1+1 := by
    rw [stage,rdim_comp,rdim_baseChange (Sp.isPullback_rat F.X.π line),F.dim]
    exact congrArg _ ((Sp.chart_polynomial _).rdim.trans (by simp))
  rw [eq] at hd
  simpa using hd.symm

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
