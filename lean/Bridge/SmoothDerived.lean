module
public import Bridge.CubicalNatural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-! Comparison of the two Godement constructions.  Resolve the Plate
sheaf first, then take degree slices. The resulting flabby complex
computes derived sections in the topological site. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X] {A B : Sheaf X}

theorem flabby (A : Sheaf X) : (degreeSheaf A.R).Flabby := by
  intro i
  apply Sheets.flabby_of_regOn
  intro W hW s hs
  let u : A.R.ΓOn W := Sheaf.Γ.mk (fun x : W => term (A.R.stalk x) i (s x))
    (fun x => (degree_regAt.mp (hs x.property)).pull (.subtype W))
    (DG.joint_of_deg i fun _ => term_deg _)
  obtain ⟨a, ha⟩ := A.R_res_surjective hW u
  let v : A.R.Γ.slice i := ⟨_, A.R.Γ.deg_part i a⟩
  refine ⟨fun x => (degreeMap (A.R.eval x)).f i v,
    Sheets.global_of_regAt fun x => degree_regAt.mpr (Sheaf.Sections.good v.val x), ?_⟩
  intro x hx
  apply Subtype.ext
  change (A.R.stalk x).part i (a x) = term (A.R.stalk x) i (s x)
  have e : a x = term (A.R.stalk x) i (s x) := DFunLike.congr_fun ha (⟨x,hx⟩ : W)
  rw [e, (term_deg (A := A.R.stalk x) (s x)).eq]

theorem qiso_degreeHom {f : A.Hom B} (h : f.QI) : (degreeHom f).Qiso :=
  fun x => (degree_qiso_iff _).mpr (h x)

def global (A : Sheaf X) : (degree A.Γ).Hom (degreeSheaf A).Rsections :=
  (degreeSheaf A).intoRsections.comp (degreeGlobal A)

theorem global_qiso (A : Sheaf X) : (global A.R).Qiso :=
  ((flabby A).qiso_intoRsections (degreeSheaf_bounded _)).comp
    (Cx.Hom.qiso_of_bijective _ (degreeGlobal_bijective _))

theorem global_natural (f : A.Hom B) :
    (degreeHom f).rg.comp (global A) = (global B).comp (degreeMap f.Γ) := by
  unfold global
  rw [← Cx.Hom.comp_assoc, ← CxSh.Hom.intoRsections, Cx.Hom.comp_assoc,
    Cx.Hom.comp_assoc]
  rfl

theorem eta_natural (f : A.Hom B) :
    (degreeHom f.R).rg.comp (degreeHom A.η).rg =
    (degreeHom B.η).rg.comp (degreeHom f).rg := by
  rw [← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]
  exact congrArg CxSh.Hom.rg (CxSh.Hom.ext fun x =>
    Cx.Hom.ext fun _ a => Subtype.ext (f.R_η x (term (A.stalk x) _ a)))

def derived (A : Sheaf X) (i : ℤ) : A.RΓ.Hi i ≃+ (degreeSheaf A).Rsections.H i :=
  (degreeEquiv A.RΓ i).symm.trans
    ((AddEquiv.ofBijective _ (global_qiso A i)).trans
      (AddEquiv.ofBijective _ ((qiso_degreeHom A.qi_η).rg i)).symm)

theorem derived_eq (A : Sheaf X) (i : ℤ) (u : A.RΓ.Hi i) :
    (degreeHom A.η).rg.H i (derived A i u) =
      (global A.R).H i ((degreeEquiv A.RΓ i).symm u) :=
  (AddEquiv.ofBijective _ ((qiso_degreeHom A.qi_η).rg i)).apply_symm_apply _

theorem inv_natural {D E : DG} (f : D.Hom E) (i : ℤ) (u : D.Hi i) :
    (degreeEquiv E i).symm (f.Hi i u) =
      (degreeMap f).H i ((degreeEquiv D i).symm u) := by
  apply (degreeEquiv E i).injective
  rw [AddEquiv.apply_symm_apply, degree_natural, AddEquiv.apply_symm_apply]

theorem derived_natural (f : A.Hom B) (i : ℤ) (u : A.RΓ.Hi i) :
    derived B i (f.RΓ.Hi i u) = (degreeHom f).rg.H i (derived A i u) := by
  apply ((qiso_degreeHom B.qi_η).rg i).injective
  rw [derived_eq, ← Cubical.squareH (eta_natural f), derived_eq,
    Cubical.squareH (global_natural f.R), inv_natural]

theorem derived_eta (A : Sheaf X) (i : ℤ) (u : A.Γ.Hi i) :
    derived A i (A.η.Γ.Hi i u) =
      (global A).H i ((degreeEquiv A.Γ i).symm u) := by
  apply ((qiso_degreeHom A.qi_η).rg i).injective
  rw [derived_eq, Cubical.squareH (global_natural A.η), inv_natural]

theorem derived_forms {D : DG} (f : D.Hom A.Γ) (i : ℤ) (u : D.Hi i) :
    derived A i ((A.η.Γ.comp f).Hi i u) =
      ((global A).comp (degreeMap f)).H i ((degreeEquiv D i).symm u) := by
  have e : (A.η.Γ.comp f).Hi i u = A.η.Γ.Hi i (f.Hi i u) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (DG.Hom.H_comp _ _) _
  rw [e, derived_eta, inv_natural, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end AbsoluteHodge.Bridge.SmoothPeriod
