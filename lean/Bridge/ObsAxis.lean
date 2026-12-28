module
public import Bridge.ObsTwist
public import Polar.ScalarAction
public import Polar.ProjectiveSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cellar

/-! Degree two of projective space is at most one-dimensional. Every
automorphism therefore acts by a similitude on the ambient class. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing VK CategoryTheory
open Module AbsoluteHodge.Polar AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {R : Type} [CommRing R] {I : Type} [Fintype I]
    (s : R →+* ℂ) (τ : ℂ ≃+* ℂ)

theorem ps_thin (x y : ((QP.ps R I).B s ℚ).slice 2) (hx : x ≠ 0) :
    ∃ c : ℚ, y = c • x := by
  refine projective_slice_thin archQ 2 ?_ s x y hx
  intro n u v hu
  obtain ⟨c,hc⟩ := P6.PathMark.Character.Space.thin (n := n) u.property
    (fun h => hu (Subtype.ext h)) v.property
  exact ⟨c,Subtype.ext hc⟩

theorem ps_scale (x : ((QP.ps R I).B s ℂ).slice 2) :
    ∃ c : ℂ, c ≠ 0 ∧ bCoeff _ τ.toRingHom.toAddMonoidHom x.val = c • x.val := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1,one_ne_zero,(map_zero _).trans (one_smul _ _).symm⟩
  let Y := QP.ps R I
  let z := (bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom).slice 2 x
  obtain ⟨u,hu⟩ := (Y.inflateN_bijective ℂ s 2).surjective x
  obtain ⟨v,hv⟩ := (Y.inflateN_bijective ℂ s 2).surjective z
  have hn : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact hx hu.symm
  obtain ⟨c,hc⟩ := thin_complex (ps_thin (I := I) s) u v hn
  rw [hc,map_smul,hu] at hv
  have e : bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom x.val = c • x.val :=
    congrArg Subtype.val hv.symm
  refine ⟨c,?_,e⟩
  intro he
  rw [he,zero_smul] at e
  exact hx (Subtype.ext ((coeff_bij τ).injective (e.trans (map_zero _).symm)))

end AbsoluteHodge.Bridge.ObsGeom
