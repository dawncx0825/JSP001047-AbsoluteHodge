module
public import Bridge.SeedStage
public import Bridge.AffinePointed
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-! Return the compactification over a pointed refinement, with a
cartesian comparison to the original family. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
open PeriodBounds.MarkedSystems
variable {W : Hall} {m : ℕ}

theorem frame_hall (Z : SchFT W.A) [Smooth Z.π] [IsAffine Z.X]
    (dim : ∀ x, Z.π.rdim x = m) :
    ∃ (D : Hall) (f : Pass D W) (M : AffineCompactification D.A),
      f.Pointed ∧ Function.Injective D.a ∧ M.d = m ∧
      Nonempty (SFT.Cart (Sp.map f.ψ) M.U Z) := by
  let : Algebra W.A ℂ := W.a.toRingHom.toAlgebra
  let := Resolution.assembled
  have fp : IsFP Z.π := by constructor
  obtain ⟨z,h⟩ := (frame_stages ℂ Z fp dim).exists
  let T := stage W.A ℂ z
  obtain ⟨P,e,d⟩ := h.realize
  obtain ⟨D,f,ρ,pt,inj,comm,_⟩ := refine_stage W (RingHom.id ℂ) rfl z
  let u := Sp.map ρ
  let v := Sp.map (algebraMap W.A T)
  have eq : u ≫ v = Sp.map f.ψ := (Sp.map_comp ..).symm.trans (congrArg Sp.map comm)
  refine ⟨D,f,P.baseChange ρ,pt,inj,d,?_⟩
  change Nonempty (SFT.Cart (Sp.map f.ψ) (P.U.baseChange u) Z)
  rw [e]
  exact ⟨(((Z.baseChange v).cart u).comp (Z.cart v)).cast eq⟩

#print axioms frame_hall
end AbsoluteHodge.Bridge.Affine
