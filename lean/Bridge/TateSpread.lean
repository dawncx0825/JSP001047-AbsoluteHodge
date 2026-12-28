module
public import Bridge.TateEmpty
public import Bridge.TatePairing
public import Bridge.AffineProjective
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]



open Cell Betti
variable {X : Panel 2 W I} {p : ℕ}


-- For nonzero source rank only. The target rail is arbitrary.
def ProjectivePairings : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
    ∀ (Z : SchFT H.A) (_ : Smooth Z.π) (_ : IsProjective Z.π) (d : ℕ),
    (∀ z, Z.π.rdim z = d) →
    ∀ (p n : ℕ) [Nonempty (Fin n)]
      (m : Marking H (Fin n) (single Z) (2*(p:ℤ))) (A : HodgeSystem 2 H (Fin n)),
      m.DefinesRail A →
      ∀ (l : ℕ) (u : Marking H (Fin l) (single Z) (2*((d-p:ℕ):ℤ)))
        (M : HodgeSystem 2 H (Fin l)), u.DefinesRail M → Paired A M p (d-p)

theorem dual_projective (h : ProjectivePairings) (inj : Function.Injective W.a)
    {Z : SchFT W.A} [Smooth Z.π] [IsProjective Z.π]
    {d n : ℕ} {A : Panel 2 W (Fin n)}
    (dim : ∀ z, Z.π.rdim z = d) {m : Marking W (Fin n) (single Z) (2*(p:ℤ))}
    (r : m.DefinesRail A.toHodgeSystem) : DualPiece A p := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl a => exact zero_piece A p
  | inr a =>
    let S := SnPair.compact Z
    have hc := Compatible.single S
    obtain ⟨y⟩ := marked_nonempty m W.zero
    obtain ⟨l,u,M,t⟩ := chooseRail W 2 (single Z) (2*((d-p:ℕ):ℤ)) hc
    exact ⟨S,d-p,FI.of (Fin l),M,⟨d,dim⟩,unit_of_point hc y (unit_any W),
      Piece.of_rail hc t,(h W inj Z inferInstance inferInstance d dim p n m _ r l u M t).dual_sq inj⟩

def DegreeTwo : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], Generator (numberPoint K) 2

theorem products (g : DegreeTwo) (h : ProjectivePairings) : ProductSpreading := by
  intro V Y proj d dim p n m b A hl hm geo sound hi int H F pt inj
  refine ⟨H,Pass.id H,rfl,?_⟩
  rw [Pass.comp_id]
  obtain ⟨f,_⟩ := from_point H
  apply product_of_dual (degree_one H) ((g H.E).pull f)
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let Z := asSFT Y
  have : Smooth Z.π := Y.smooth
  have : IsProjective Z.π := asSFT_projective Y proj
  have dz : ∀ z, Z.π.rdim z = d :=
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim (f := Z.π) (n := d)).mp dim |>.2
  let T := Z.baseChange (Sp.map F.ψ)
  let x := Z.cart (Sp.map F.ψ)
  have sm : Smooth T.π := MorphismProperty.of_isPullback (P := @Smooth) x.pb inferInstance
  have pr : IsProjective T.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) x.pb inferInstance
  have dt (y : T.X) : T.π.rdim y = d :=
    (Scheme.Hom.rdim_baseChange x.pb y).trans (dz _)
  have hc := Cell.Along.isCart_singleCart x
  have hz := (geometric_source Y proj).compatible
  obtain ⟨u,w⟩ := BettiMarkingLaws.pull m F _ hc
  have hs := MarkedGeneratorLaws.rail_pull hz hc w hm.toDefinesRail
  exact dual_projective h inj dt hs

theorem absolute (g : DegreeTwo) (h : ProjectivePairings) (c : AffineCusp) : JSP001047 :=
  absolute_of_products (products g h) c

#print axioms dual_projective
#print axioms products
#print axioms absolute
#check absolute
end AbsoluteHodge.Bridge.RankTest.Tate
