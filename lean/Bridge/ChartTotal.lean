module
public import Bridge.ChartRotate
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())


theorem total_snc {D J : Y.X.IdealSheafData} {E : (R₁).X.IdealSheafData}
    {g b : Y.X.Raw} (sn : Y.π.SNC (two D J))
    (da : ∀ z, J.stalk z = Ideal.span {g z}) (db : ∀ z, D.stalk z = Ideal.span {b z})
    (e : ∀ z, E.stalk z = Ideal.span {linear Y g b z}) :
    (R₁).π.SNC (two (D.comap (f₁)) E) := by
  have := sn.smooth
  have : Smooth (f₁) := MorphismProperty.of_isPullback (prod_pb Y (A₁)).flip inferInstance
  have h : (R₁).π.SNC (two (D.comap (f₁)) (J.comap (f₁))) := by
    have t := sn.precomp (f₁)
    have eq : two (D.comap (f₁)) (J.comap (f₁)) =
        fun k => (two D J k).comap (f₁) := by
      funext k
      cases k <;> rfl
    rw [eq];exact t
  apply snc_iff.mpr
  intro z
  let u := (f₁).rawMap g z
  let v := (f₁).rawMap b z
  by_cases hv : IsUnit v
  · exact outside (Y := R₁) _ _ z _ _ hv (stalk_section _ db _) (e _) (slope_coord g b _ hv)
  by_cases hu : IsUnit u
  · have ht : ¬ IsUnit ((t₁) z * v) := fun h' => hv (isUnit_of_mul_isUnit_right h')
    have he : IsUnit (linear Y g b z) := by
      by_contra n
      have h1 : u + (t₁) z * v ∈ maximalIdeal _ := n
      have h2 : (t₁) z * v ∈ maximalIdeal _ := ht
      exact (show ¬ IsUnit u from (show u ∈ maximalIdeal _ by simpa using sub_mem h1 h2)) hu
    refine (h.sncAt z).of_stalk_eq (fun i => ((two (D.comap (f₁)) E i).qcAt_stalk z).fgAt)
      (e := Subtype.val) Subtype.val_injective ?_
    rintro ⟨(_|k),_⟩
    · change E.stalk z = (J.comap (f₁)).stalk z
      rw [e,stalk_section _ da,Ideal.span_singleton_eq_top.mpr he,Ideal.span_singleton_eq_top.mpr hu]
    · rfl
  exact both (Y := R₁) _ _ _ z (h.sncAt _) u v ((t₁) z) hu hv
    (stalk_section _ da _) (stalk_section _ db _) (e _)

#print axioms total_snc
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
