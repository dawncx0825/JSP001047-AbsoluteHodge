module
public import Bridge.CornerScheme
public import Bridge.SharpBetti
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry

/-! Transport ordinary and compact-support probes over a continuous path.
The SNC condition is needed for the closed complement, not for the path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open Scheme.IdealSheafData
set_option maxHeartbeats 1700000
variable {A : Type} [CommRing A] (p : C(↑unitInterval,(Sp A).pt ℂ))

abbrev track (X : SchFT A) := (SFT.anProbe p).obj X
abbrev run {X Y : SchFT A} (f : X ⟶ Y) := ((SFT.anProbe p).map f).hom
abbrev atTime (X : SchFT A) (t : unitInterval) : C(X.pt (p t),track p X) :=
  ((SpaceOver.ev p t rfl).app ((SFT.anOver (Sp A)).obj X)).hom

variable {X Y : SchFT A} (f : X ⟶ Y)

theorem run_range : range (run p f) =
    {z : track p Y | z.val.1 ∈ range f.hom.pt} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.1,rfl⟩
  · rintro ⟨x,h⟩
    have e : X.π.pt x = p z.val.2 := by
      rw [← f.pt_over x,h]
      exact z.property
    exact ⟨⟨(x,z.val.2),e⟩,Subtype.ext (Prod.ext h rfl)⟩

theorem run_open [IsOpenImmersion f.hom] : IsOpenEmbedding (run p f) := by
  have hf := f.hom.isOpenEmbedding_pt
  refine ⟨(IsEmbedding.of_comp_iff (g := Subtype.val) .subtypeVal).mp ?_,?_⟩
  · exact (hf.isEmbedding.prodMap (show IsEmbedding (id : ↑unitInterval → ↑unitInterval) from .id)).comp .subtypeVal
  · rw [run_range]
    exact hf.isOpen_range.preimage (((SpaceOver.probeFst p).app ((SFT.anOver (Sp A)).obj Y)).hom.continuous)

def takePair (t : unitInterval) (i : ℤ) :
    relCohom ℚ (run p f) i →ₗ[ℚ] relCohom ℚ (f.an (p t)) i :=
  relPullH ℚ _ _ (atTime p Y t) (atTime p X t) rfl i

theorem takePair_bijective [StiffGeometry] (M : AffineCompactification A)
    (u : Sp A ⟶ Sp ℚ) (t : unitInterval) (i : ℤ) :
    let F : Fiber A := ⟨M,p t,u⟩
    Function.Bijective (takePair p F.bdryAlg t i) := by
  let F : Fiber A := ⟨M,p t,u⟩
  have := IsProjective.isProper M.bar.π
  have := M.snc.smooth
  have h := SFT.rigid_of_sncAt p F.bdryAlg (D := M.D)
    (fun x _ => M.snc.sncAt _) (fun b => ¬ ∀ k, ¬ b k) (by
      intro y
      rw [Fiber.bdryAlg,SFT.closedImm_hom,range_subschemeι,coe_support_vanishingIdeal]
      exact not_congr (M.range y))
  exact relPullH_bijective ℚ (F.bdryAlg.an (p t)) (run p F.bdryAlg) (atTime p M.bar t) (atTime p (F.X.closedSub (vanishingIdeal F.U.compl)) t) rfl
    ((SFT.rigid_of_smooth (X := M.bar) p).qiso ℚ (.id _) t (.interval _) rfl)
    (h.qiso ℚ (.id _) t (.interval _) rfl) i

#print axioms run_open
#print axioms takePair_bijective
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
