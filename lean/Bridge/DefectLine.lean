module
public import Bridge.DefectPass
public import Bridge.CurveChart
public import OAI.NumberTheory.BirchSwinnertonDyer.Top

/-! Pullback to an arbitrary finite étale cover of a punctured line,
allowing disconnected covers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] {X : QP R} (hX : X.Proj)

theorem fixedPart_spec {k : Type} [Field k] [CharZero k]
    (a : k →+* S) (ha : a.Smooth) (s : k →+* ℂ)
    (hb : IsBouquet ((Sch.spec a).pt s)) (b : R →+* S) (n : ℤ) :
    fixedPart hX (n := n) ((Param.spec a s).pre b).continuous_val := by
  let T := (hX.bc b).woven.threaded (Param.spec a s)
  have e {x y : (Sch.spec a).pt s} (γ : PathQ x y)
      (v : (X.B (x.1.comp b) ℂ).slice n) :
      ride hX (γ.push ((Param.spec a s).pre b).continuous_val) v =
      (T.motionQ ℂ γ).slice n v := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  intro x y γ v hv p
  rw [e,e]
  exact defect_of_fixed (hX.bc b) ha hb v (fun δ => (e δ v).symm.trans (hv δ)) γ p

open Polynomial
abbrev openLine (P : ℂ[X]) := (algebraMap ℂ[X] (Localization.Away P)).comp (algebraMap ℂ ℂ[X])

theorem plane_openLine {P : ℂ[X]} (hp : P ≠ 0) :
    PlaneLike ((Sch.spec (openLine P)).pt (.id ℂ)) := by
  let b := algebraMap ℂ[X] (Localization.Away P)
  let u := Sch.specMap (a := algebraMap ℂ ℂ[X]) b rfl
  have : AlgebraicGeometry.Etale u.scheme.left := (Sch.etale_specMap_iff rfl).mpr
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway P))
  let π := (poly_coord (.id ℂ)).symm ∘ u.app (.id ℂ)
  have hl : IsLocalHomeomorph π :=
    (poly_coord (.id ℂ)).symm.isLocalHomeomorph.comp (u.isLocalHomeomorph_app _)
  have hi : Function.Injective π := by
    intro x y h
    have eq := (poly_coord (.id ℂ)).symm.injective h
    exact Subtype.ext (IsLocalization.ringHom_ext (Submonoid.powers P) (congrArg Subtype.val eq))
  apply PlaneLike.of_isEmbedding (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hl.continuous hi hl.isOpenMap).isEmbedding
  apply (P.roots.toFinset.finite_toSet).subset
  intro z hz
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hp]
  by_contra h
  have hu : ∀ a : Submonoid.powers P, IsUnit (evalRingHom z (a:ℂ[X])) := by
    rintro ⟨_,m,rfl⟩
    change IsUnit (evalRingHom z (P ^ m))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr h).pow m
  let w : Localization.Away P →+* ℂ := IsLocalization.lift hu
  have hw : w.comp b = evalRingHom z := RingHom.ext (IsLocalization.lift_eq hu)
  have e : w.comp (openLine P) = RingHom.id ℂ := by
    rw [show w.comp (openLine P) = (w.comp b).comp (algebraMap ℂ ℂ[X]) from rfl,hw]
    ext a
    exact eval_C
  apply hz
  refine ⟨⟨w,e⟩,?_⟩
  exact (RingHom.congr_fun hw X).trans (eval_X (x := z))

theorem fixedPart_line {P : ℂ[X]} (hp : P ≠ 0)
    (u : Localization.Away P →+* S) (hu : u.IsEtCover)
    (b : R →+* S) (n : ℤ) :
    fixedPart hX (n := n) ((Param.spec (u.comp (openLine P)) (.id ℂ)).pre b).continuous_val := by
  let a := openLine P
  have h : a.Smooth := RingHom.Smooth.stableUnderComposition _ _
    (RingHom.smooth_algebraMap.mpr {})
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway P)).smooth_ET
  have h' : (u.comp a).Smooth := RingHom.Smooth.stableUnderComposition _ _ h hu.etale.smooth_ET
  have := Sch.isSeparated_spec_hom a
  have hu' := (Sch.isEtCover_specMap u (f := a) rfl).mpr hu
  exact fixedPart_spec hX _ h' (.id ℂ)
    ((plane_openLine hp).isBouquet.of_cover (hu'.top (.id ℂ))) b n

end AbsoluteHodge.Bridge.Disk
