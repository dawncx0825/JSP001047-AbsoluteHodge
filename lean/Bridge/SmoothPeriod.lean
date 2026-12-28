module
public import Bridge.SmoothDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmComparison

/-! Identification of the genuine cubical period map via the de Rham
unit in the same constant Godement complex as the simplicial comparison. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X]

def constants (X : Type) [TopologicalSpace X] (K : Type) [AddCommGroup K] :
    (Cubical.constant X K).Hom (degreeSheaf (Sheaf.constant X K)) where
  app _ := degreeSingle K
  map _ := Sheets.map_from_const fun _ => Sheets.global_of_regAt fun _ =>
    degree_regAt.mpr (Filter.Eventually.of_forall fun _ => rfl)

theorem constants_qiso (X : Type) [TopologicalSpace X] (K : Type) [AddCommGroup K] :
    (constants X K).Qiso := fun _ => degreeSingle_qiso K

theorem augmentation_eq (X : Type) [TopologicalSpace X] (K : Type) [AddCommGroup K] :
    Cubical.augmentation X K = (degreeHom (Sing.CoSheaf.cnst X K)).comp (constants X K) :=
  CxSh.Hom.ext fun _ => rfl

variable (M : Stage X)

def unit : (Cubical.constant X ℂ).Hom (degreeSheaf M.deRham) :=
  (degreeHom M.deRhamUnit).comp (constants X ℂ)

theorem unit_qiso : (unit M).Qiso :=
  fun x => (qiso_degreeHom M.deRhamUnit_qi x).comp (constants_qiso X ℂ x)

def forms : (degree M.dR).Hom (degreeSheaf M.deRham).Rsections :=
  (global M.deRham).comp (degreeMap M.dRToΓ)

theorem forms_eq (i : ℤ) (x : M.dR.Hi i) :
    derived M.deRham i (M.dRToRΓ.Hi i x) =
      (forms M).H i ((degreeEquiv M.dR i).symm x) :=
  derived_forms M.dRToΓ i x

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

theorem cs_period (K : Type) [AddCommGroup K] (i : ℤ)
    (x : (Sheaf.constant X K).RΓ.Hi i) :
    (constants X K).rg.H i (Cubical.equiv X K i ((CS.period X K).slice i x)) =
      derived (Sheaf.constant X K) i x := by
  let y := (CS.period X K).slice i x
  have e : (Sing.CoSheaf.cnst X K).RΓ.Hi i x =
      ((Sing.CoSheaf X K).η.Γ.comp (Sing.CoSheaf.toΓ X K)).Hi i y := by
    apply Subtype.ext
    exact (CS.period_eq X x.val y.val).mp rfl
  have hq : (degreeHom (Sing.CoSheaf.cnst X K)).Qiso :=
    qiso_degreeHom (fun x => Sing.CoSheaf.cnst_qi K x)
  apply (hq.rg i).injective
  rw [← derived_natural, e, derived_forms, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_comp, ← augmentation_eq]
  exact Cubical.equiv_eq X K i y

theorem smPeriod_eq (i : ℤ) (x : M.deRham.RΓ.Hi i) :
    (unit M).rg.H i (Cubical.equiv X ℂ i (M.smPer.slice i x)) =
      derived M.deRham i x := by
  obtain ⟨a, rfl⟩ := ((DG.Hom.qi_iff_Hi _).mp M.deRhamUnit_RΓ_qi i).surjective x
  have e : M.smPer.slice i (M.deRhamUnit.RΓ.Hi i a) = (CS.period X ℂ).slice i a :=
    Subtype.ext (M.smPer_unit a.val)
  rw [e, derived_natural, unit, CxSh.Hom.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    cs_period]

theorem period_eq (i : ℤ) (x : M.dR.Hi i) :
    (unit M).rg.H i (Cubical.equiv X ℂ i (M.per.slice i x)) =
      (forms M).H i ((degreeEquiv M.dR i).symm x) := by
  have e : M.smPer.slice i (M.dRToRΓ.Hi i x) = M.per.slice i x :=
    Subtype.ext (M.smPer_dRToRΓ x.val)
  rw [← e, smPeriod_eq, forms_eq]

end AbsoluteHodge.Bridge.SmoothPeriod
