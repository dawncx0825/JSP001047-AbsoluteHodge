module
public import Bridge.RationalParameters
public import Bridge.CurveAway
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover

/-! A model finite étale over a principal open of rational affine space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}

set_option maxHeartbeats 800000 in
theorem rational_spread (hd : Algebra.trdeg ℚ K = n)
    (v : Parameters n →+* K) (hv : Function.Injective v)
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (f : Parameters n), f ≠ 0 ∧
      ∃ (R : Type) (_ : CommRing R) (b : Localization.Away f →+* R),
        b.IsEtCover ∧ ∃ j : R →+* K, Function.Injective j ∧
        (j.comp b).comp (algebraMap (Parameters n) (Localization.Away f)) = v ∧
        ∃ (Z : QP R), Z.Proj ∧ Nonempty (Z.bc j ≅ asQP Y hs hp) := by
  let F := FractionRing (Parameters n)
  let _ := v.toAlgebra
  obtain ⟨_,_,_⟩ := rational_parameters hd v hv
  obtain ⟨S,_,_,_,_,j,hj,Z,hZ,⟨e⟩⟩ := etale_model (Parameters n) F Y hs hp
  have : Algebra.IsAlgebraic (Parameters n) F := IsLocalization.isAlgebraic F (nonZeroDivisors (Parameters n))
  have : Algebra.IsAlgebraic (Parameters n) K := Algebra.IsAlgebraic.trans (Parameters n) F K
  have : Algebra.IsAlgebraic (Parameters n) S := .of_injective j hj
  obtain ⟨f,hf,hfin,het⟩ := curve_away (Parameters n) S
  let y := algebraMap (Parameters n) S f
  have hy : j y ≠ 0 := by
    rw [show j y = _ from j.commutes f]
    exact (map_ne_zero_iff v hv).mpr hf
  let R := Localization.Away y
  let u := algebraMap S R
  have hu : ∀ t : Submonoid.powers y, IsUnit (j.toRingHom t) := by
    rintro ⟨_,m,rfl⟩
    change IsUnit (j (y ^ m))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hy).pow m
  let c : R →+* K := IsLocalization.lift hu
  have hcu : c.comp u = j.toRingHom := RingHom.ext (IsLocalization.lift_eq hu)
  have hci : Function.Injective c := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun x z => ⟨fun h => by rw [← hcu]; exact congrArg c h,fun h => congrArg u (hj h)⟩
  refine ⟨f,hf,R,_,Localization.awayMap (algebraMap (Parameters n) S) f,⟨hfin,het⟩,c,hci,?_,Z.bc u,hZ.bc u,?_⟩
  · apply RingHom.ext
    intro x
    unfold Localization.awayMap IsLocalization.Away.map
    simp only [RingHom.comp_apply]
    rw [IsLocalization.map_eq]
    exact (DFunLike.congr_fun hcu _).trans (j.commutes x)
  · change Nonempty (Z.bc (c.comp u) ≅ asQP Y hs hp)
    rw [hcu]
    exact ⟨e⟩

end AbsoluteHodge.Bridge

