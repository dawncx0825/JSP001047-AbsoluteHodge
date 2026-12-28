module
public import Bridge.DyadicPair
public import Bridge.SharpStrand

/-! Apply the conjugate-section theorem at the actual ramified moving pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2200000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology Analytic Puiseux Disk.Shore LaurentSeries
open scoped TensorProduct
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)

namespace Ramified
open Polynomial
def axis (t : ℂ) := eval₂RingHom W.a.toRingHom (t ^ Q.r)

theorem axis_hol : HolAt (fun t => Sp.pt (Q.axis t)) 0 := by
  let := W.a.toRingHom.toAlgebra
  exact Sp.regAt_pt_iff.mpr (regAt_pi'.mpr <| Eventually.of_forall fun _ p =>
    holAt_of_analyticAt ((analyticAt_id.pow Q.r).aeval_polynomial p))

theorem clock_at_zero (z : ℂ) (p : W.A[X]) :
    AtZero ((Q.C.setting Q.H.zero z).float (Q.clockMap p)) (fun t => Q.axis t p) := by
  let S := Q.C.setting Q.H.zero z
  have base (t : P.H.A) : Q.k.ψ (P.C.baseHom.ψ t) = Q.C.baseHom.ψ (Q.F.ψ t) :=
    congrArg (fun g => g.ψ t) Q.branch.base
  have hc (t : W.A) : S.float (Q.clockMap (Polynomial.C t)) = HahnSeries.C (W.a t) := by
    have e : Q.clockMap (Polynomial.C t) = Q.C.baseHom.ψ (Q.F.ψ (P.F.ψ t)) := by
      simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,base]
    rw [e]
    change (Q.C.arc (Q.H.loc Q.H.zero).toRingHom X z).float (algebraMap Q.H.A Q.C.B _) = _
    rw [PuncturedLineData.arc_base,Q.H.loc_zero]
    exact congrArg HahnSeries.C
      (congrArg (fun y : W.Pt => y t) (P.pt.comp Q.pt).anchored)
  have hw : S.float (Q.clockMap X) = (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ Q.r := by
    have e : Q.clockMap X = Q.C.w ^ Q.r := by
      simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_X,coe_eval₂RingHom,eval₂_X]
      exact Q.branch.power
    rw [e,map_pow,setting_single]
  change AtZero (S.float _) _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n t =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, hc, map_pow, map_pow, hw, ← pow_mul,
      HahnSeries.single_pow]
    refine ((AtZero.C _).mul (AtZero.single _ _)).congr (Eventually.of_forall fun s => ?_)
    simp [axis]
    left
    rw [← Nat.cast_mul,zpow_natCast,pow_mul]

theorem center_fixed (σ : ℂ →+* ℂ) (k : ∀ t, σ (Q.H.loc Q.H.zero t) = Q.H.loc Q.H.zero t) :
    σ.comp (Q.axis 0) = Q.axis 0 := by
  apply Polynomial.ringHom_ext
  · intro t
    rw [Q.H.loc_zero] at k
    have e : Q.H.a (Q.F.ψ (P.F.ψ t)) = W.a t :=
      congrArg (fun y : W.Pt => y t) (P.pt.comp Q.pt).anchored
    simp only [axis,RingHom.comp_apply,coe_eval₂RingHom,eval₂_C,Sol.coe_toRingHom]
    rw [← e,k]
  · simp [axis,Q.nz]

local instance clockAlg : Algebra W.A[X] Q.C.W.A := Q.clockMap.toAlgebra
abbrev point (z : ℂ) := (Q.C.W.loc (Q.T.atZ Q.H.zero z)).toRingHom
abbrev sectionAt (B : Type) [CommRing B] [Algebra W.A[X] B] (z : ℂ) :=
  Sol ((Q.point z).comp Q.clockMap) B

theorem chart {L : Type} [CommRing L] [Algebra W.A[X] L] [Algebra.Etale W.A[X] L]
    (y : L →+* ℂ) (hy : y.comp (algebraMap W.A[X] L) = Q.axis 0)
    (σ : ℂ →+* ℂ) (k : ∀ t, σ (Q.H.loc Q.H.zero t) = Q.H.loc Q.H.zero t) :
    ∃ f g : ℂ → L →+* ℂ, HolAt (fun t => Sp.pt (f t)) 0 ∧ HolAt (fun t => Sp.pt (g t)) 0 ∧
      f 0 = y ∧ g 0 = σ.comp y ∧
      (∀ᶠ t in 𝓝 0, (f t).comp (algebraMap W.A[X] L) = Q.axis t ∧
        (g t).comp (algebraMap W.A[X] L) = Q.axis t) ∧
      ∀ᶠ z in comap Complex.im atTop, Q.C.Good Q.H.zero z ∧
        ∃ j k : Q.sectionAt L z, j.toRingHom = f (q z) ∧ k.toRingHom = g (q z) ∧
          Puiseux.Follows (A := Q.C.W.A) (Q.C.setting Q.H.zero z) (Q.C.setting Q.H.zero z) σ
            (j.extendTensor (σ := Q.point z)).toRingHom (k.extendTensor (σ := Q.point z)).toRingHom := by
  obtain ⟨f,hf,ef,pf⟩ := Paired.lift_section Q.axis_hol y hy
  obtain ⟨g,hg,eg,pg⟩ := Paired.lift_section Q.axis_hol (σ.comp y)
    (by rw [RingHom.comp_assoc,hy,Q.center_fixed σ k])
  refine ⟨f,g,hf,hg,ef,eg,pf.and pg,?_⟩
  have t : Tendsto q (comap Complex.im atTop) (𝓝 0) := by
    rw [q_eq]
    exact (Function.Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds
  have hfg := Paired.follows (B := Q.C.W.A) (σ := σ) hf hg (fun d => by rw [ef,eg];rfl) pf pg
  filter_upwards [Q.C.eventually_good Q.cusp Q.H.zero,t.eventually pf,t.eventually pg,
    t.eventually hfg] with z hz ez wz tz
  have e : (Q.point z).comp Q.clockMap = Q.axis (q z) := by
    rw [point,Q.clock_read _ ((Q.T.base _ _ hz).trans Q.H.loc_zero),Q.T.w _ _ hz]
    rfl
  let j : Q.sectionAt L z := ⟨f (q z),DFunLike.congr_fun (ez.trans e.symm)⟩
  let l : Q.sectionAt L z := ⟨g (q z),DFunLike.congr_fun (wz.trans e.symm)⟩
  exact ⟨hz,j,l,rfl,rfl,tz _ _ rfl (Q.T.reports hz) (Q.C.conjugate_setting k z z)
    (Q.clock_at_zero z) j l rfl rfl⟩

#print axioms chart
end Ramified
end AbsoluteHodge.Bridge.Affine.Pencil
