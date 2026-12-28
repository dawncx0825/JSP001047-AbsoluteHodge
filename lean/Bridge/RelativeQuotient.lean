module
public import Bridge.RelativeRamified
public import Bridge.QuotientRail
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Quotient by the image of a projective ambient scheme. The kernel
description is simultaneous at all marks, in the original lattice basis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell Matrix
variable {H : Hall} {Y X : SchFT H.A} {I : Type} [Fintype I] [DecidableEq I]
    {i : ℤ} {m : Marking H I (single Y) i} {R : HodgeSystem 2 H I}

def Restricted (f : Y ⟶ X) (m : Marking H I (single Y) i) (s : H.Mark) (v : I × Unit → ℚ) :=
  ∃ w, pullB (H.seat (H.loc s)) ℚ i (singleMap f) w =
    (m.b s).equivFun.symm (fun j => v (j,()))

theorem relative_quotient (f : Y ⟶ X) (hx : Compatible (single X)) (hy : Compatible (single Y))
    (hm : m.DefinesRail R) {a : ℤ}
    (pol : (R.tensor (HodgeSystem.tate 2 H a)).IntegralVariation 0) :
    ∃ (n : ℕ) (V : HodgeSystem 2 H (Fin n))
      (u : (R.tensor (HodgeSystem.tate 2 H a)).Map V),
      u.Epi ∧ V.IntegralVariation 0 ∧ ∀ s v, u.β *ᵥ v = 0 ↔ Restricted f m s v := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨l,k,_⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid hx) i
  obtain ⟨A,hA,_⟩ := MarkedGeneratorLaws.rail 2 hx k
  obtain ⟨b,hb⟩ := MarkedGeneratorLaws.rail_map hx hy hA hm (singleMap f)
  obtain ⟨n,V,u,epi,ker,p⟩ := Disk.integral_quotient
    (b.tensor (.id (HodgeSystem.tate 2 H a))) pol
  refine ⟨n,V,u,epi,p,fun s v => ?_⟩
  change v ∈ u.β.mulVecLin.ker ↔ _
  rw [ker,HodgeSystem.Map.tensor_β,HodgeSystem.Map.id_β,Disk.Projection.twist_image]
  have he (w : Fin l → ℚ) :
      pullB (H.seat (H.loc s)) ℚ i (singleMap f) ((k.b s).equivFun.symm w) =
      (m.b s).equivFun.symm (b.β *ᵥ w) := by
    rw [Module.Basis.equivFun_symm_apply,map_sum,Module.Basis.equivFun_symm_apply]
    simp only [map_smul]
    exact (hb s).mulVec w
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨_,(he w).trans (congrArg (m.b s).equivFun.symm hw)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := (k.b s).equivFun.symm.surjective x
    exact ⟨w,(m.b s).equivFun.symm.injective ((he w).symm.trans hx)⟩

#print axioms relative_quotient
end AbsoluteHodge.Bridge.Affine.Pencil
