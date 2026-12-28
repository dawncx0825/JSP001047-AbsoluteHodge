module
public import Bridge.PrincipalTarget
public import Bridge.DefectSlice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! Restrict simultaneously to each clopen relative dimension stratum. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec MumfordTate.Spec.Patch Curves
open Disk ObsGeom
open scoped Common.Analytic

def DimensionFrames : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (h : Z.Proj) (d : ℕ) (_ : Z.Dim d)
    (a : domainQ f) (p : ℕ),
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (e : (Z.B (principalMap f a) ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (I → ℂ))
      (X : Obs a I),
      X.F = flags h (principalMap f) (2*(p:ℤ)) (a := a) e p ∧
      (∀ v : I → ℂ, (∀ i, ∃ m : ℤ, (m:ℂ) = v i) →
        ∃ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)), e (scalarBetti (T := Z) w) = v) ∧
      ∀ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)),
        ∀ j, ∃ q : ℚ, ↑q = e (scalarBetti (T := Z) w) j

def DimensionIsolation : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (h : Z.Proj) (d : ℕ) (_ : Z.Dim d), SliceIsolation h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem persistence_of_dimensions (fr : DimensionFrames) (iso : DimensionIsolation) :
    RationalPersistence := by
  intro n f Z h x hx p z hz γ
  obtain ⟨a,rfl⟩ := (principalPoints f).surjective x
  have ha := principal_independent f _ hx
  rw [Homeomorph.symm_apply_apply] at ha
  let s := principalPoints f a
  let m := 2*(p:ℤ)
  let t := (h.woven.motionQ ℚ γ).slice m z
  let w := scalarBetti (T := Z) t
  change w.val ∈ (Z.MH s).F p
  apply (defect_zero_iff h s m p w).mp
  have van (j : Set.range Z.dimAt) :
      ((Z.pieceι j).B s ℂ).slice m (defect h s m p w) = 0 := by
    let u := Z.pieceι j
    let H := Z.piece_proj h j
    rw [defect_natural H h u,defect_zero_iff]
    obtain ⟨I,_,_,e,X,he,hi,hq⟩ := fr n f _ H _ (Z.piece_dim j) a p
    let q := (u.B s ℚ).slice m z
    have hq' : complexBetti q.val ∈ ((Z.piece j).MH s).F p :=
      (congrArg (fun r => r ∈ ((Z.piece j).MH s).F p)
        (bPull_bCoeff (u.cont s) (algebraMap ℚ ℂ).toAddMonoidHom z.val)).mp <|
        (QP.MH_pull u s).f p hz
    have hloop := chosen_loop H (p := p) ha q hq' e X he (hq q)
      (isolated_of_rational H e X he (iso n f _ H _ (Z.piece_dim j)) hi) γ
    change complexBetti (H.woven.motionQ ℚ γ (u.B s ℚ z.val)) ∈ _ at hloop
    have eq : H.woven.motionQ ℚ γ (u.B s ℚ z.val) = u.B s ℚ t.val :=
      H.woven.universal.motionQ_natural h.woven.universal ℚ u γ z.val
    rw [eq] at hloop
    exact (congrArg (fun r => r ∈ ((Z.piece j).MH s).F p)
      (bPull_bCoeff (u.cont s) (algebraMap ℚ ℂ).toAddMonoidHom t.val)).mpr hloop
  have op (j : Set.range Z.dimAt) := (Z.pieceι j).hom.isOpenEmbedding_app s
  have cl (j : Set.range Z.dimAt) := (Z.pieceι j).hom.isClosedEmbedding_app s
  apply Subtype.ext
  refine Sing.bPull_ext_clopen (fun j => (op j).isEmbedding)
    (fun j => ⟨(cl j).isClosed_range, (op j).isOpen_range⟩) ?_ _ _ ?_
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    exact ⟨⟨_, _, Z.dimAt_support y⟩, (Z.piece_app _ y).mpr rfl⟩
  · intro j
    rw [show (0 : (Z.B s ℂ).slice m).val = 0 from rfl, map_zero]
    exact congrArg Subtype.val (van j)

theorem absolute_of_dimensions (fr : DimensionFrames) (iso : DimensionIsolation) : JSP001047 :=
  absolute_of_lifts (lifts_of_persistence Geo.Mixed.assembled (persistence_of_dimensions fr iso))

end AbsoluteHodge.Bridge

