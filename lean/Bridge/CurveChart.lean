module
public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-! Local analytic coordinates on an étale cover of the line. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Polynomial AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common
open scoped Common.Analytic

variable {k R : Type} [Field k] [CommRing R]

def poly_coord (σ : k →+* ℂ) : ℂ ≃ₜ (Sch.spec (algebraMap k k[X])).pt σ where
  toEquiv := GS.Vector.ptEquiv σ
  continuous_toFun := by
    apply Sch.continuous_spec_iff.mpr
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n a =>
      change Continuous fun z : ℂ => eval₂RingHom σ z (monomial n a)
      simp only [coe_eval₂RingHom,eval₂_monomial]
      fun_prop
  continuous_invFun := Sch.continuous_spec X

theorem line_chart (f : k[X]) (b : Localization.Away f →+* R) (hb : b.IsEtCover)
    {a : k →+* R} (he : b.comp ((algebraMap k[X] (Localization.Away f)).comp (algebraMap k k[X])) = a)
    (σ : k →+* ℂ) (x : (Sch.spec a).pt σ) :
    ∃ (U : Set ℂ) (_ : IsOpen U) (_ : SimplyConnectedSpace U) (i : U → (Sch.spec a).pt σ)
      (_ : IsLocalHomeomorph i) (z : U), i z = x ∧
      ∀ w : U, (i w).1 (b (algebraMap k[X] (Localization.Away f) X)) = w.val := by
  let d := b.comp (algebraMap k[X] (Localization.Away f))
  have hd : d.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)) hb.etale
  have hc : d.comp (algebraMap k k[X]) = a := he
  let u := Sch.specMap d hc
  have : Etale u.scheme.left := (Sch.etale_specMap_iff hc).mpr hd
  let π := (poly_coord σ).symm ∘ u.app σ
  have hπ : IsLocalHomeomorph π :=
    (poly_coord σ).symm.isLocalHomeomorph.comp (u.isLocalHomeomorph_app σ)
  obtain ⟨e,hx,heq⟩ := hπ x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let U := Metric.ball (e x) r
  have : ContractibleSpace U := (convex_ball _ _).contractibleSpace (Metric.nonempty_ball.mpr hr)
  let i : U → (Sch.spec a).pt σ := fun w => e.symm w.val
  refine ⟨U,Metric.isOpen_ball,inferInstance,i,?_,⟨e x,Metric.mem_ball_self hr⟩,e.left_inv hx,?_⟩
  · have hi : Topology.IsOpenEmbedding (Set.inclusion hs) :=
      ⟨Topology.IsEmbedding.inclusion hs, by
        rw [Set.range_inclusion]
        exact Metric.isOpen_ball.preimage continuous_subtype_val⟩
    exact e.symm.isOpenEmbedding_restrict.isLocalHomeomorph.comp hi.isLocalHomeomorph
  · intro w
    change π (e.symm w.val) = w.val
    rw [heq]
    exact e.right_inv (hs w.property)

end AbsoluteHodge.Bridge
