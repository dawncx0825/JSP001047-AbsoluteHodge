module
public import Bridge.OrbitRealThree
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! Smooth projective inputs for the arithmetic restriction tests follow
from the relative embedding in the measuring family. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} {G : TameFamily F} {S : Scheme.{0}} {Y : SFT S}
    (A : G.Slice Y)

include A in
theorem projective (a : S ⟶ Sp ℚ) : IsProjective Y.π := by
  let c := F.X.cart a
  let Z := F.X.baseChange a
  let f : Y ⟶ Z :=
    ⟨c.pb.lift A.p Y.π (Subsingleton.elim ..), c.pb.lift_snd ..⟩
  have eq : f.hom ≫ c.hom = A.p := c.pb.lift_fst ..
  have : IsSeparated (prod.lift Z.π c.hom) :=
    @IsSeparated.of_comp _ _ _ _ prod.fst (by rw [prod.lift_fst]; infer_instance)
  have : IsClosedImmersion (f.hom ≫ prod.lift Z.π c.hom) := by
    rw [prod.comp_lift,f.over,eq]; exact A.closed
  have : IsClosedImmersion f.hom := .of_comp _ (prod.lift Z.π c.hom)
  have : IsProjective Z.π := IsProjective.of_isPullback c.pb F.projective
  rw [← f.over]
  exact IsProjective.comp_isClosedImmersion ..

theorem admissible {H : Hall} {Z : SchFT H.A} [Smooth Z.π] [IsProjective Z.π] :
    Compatible (single Z) := .single (SnPair.compact Z)

theorem sliced {H : Hall} {Z : SchFT H.A} (B : G.Slice Z) : Compatible (single Z) := by
  have := B.smooth
  have := projective B (Sp.map (algebraMap ℚ H.A))
  exact admissible

end AbsoluteHodge.Bridge.Disk.Projection
