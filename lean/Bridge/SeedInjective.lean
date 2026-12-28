module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral

/-! A generic tuple on the base remains generic on the selected integral
finite sheet. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open MvPolynomial

private theorem localization_injective {R T : Type} [CommRing R] [CommRing T]
    (M : Submonoid R) [Algebra R T] [IsLocalization M T] (f : T →+* ℂ)
    (h : Function.Injective (f.comp (algebraMap R T))) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M x
  change x * algebraMap R T b.val = algebraMap R T a at he
  have ha : a = 0 := by
    apply h
    rw [RingHom.comp_apply,← he,map_mul,hx,zero_mul,map_zero]
  rw [ha,map_zero] at he
  exact (IsLocalization.map_units T b).mul_right_cancel (by rw [zero_mul]; exact he)

private theorem finite_injective {R A : Type} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] (z : A →+* ℂ)
    (h : Function.Injective (z.comp (algebraMap R A))) : Function.Injective z := by
  have : Nontrivial R := ⟨0,1,fun he => zero_ne_one (α := A)
    (by simpa using congrArg (algebraMap R A) he)⟩
  apply (injective_iff_map_eq_zero z).mpr
  intro x hx
  by_contra hn
  have ha := (Algebra.IsIntegral.of_finite R A).isIntegral x
  obtain ⟨r,hr,t,ht⟩ := ha.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  apply hr
  apply h
  rw [RingHom.comp_apply,ht,map_mul,hx,zero_mul,map_zero]

theorem skin_injective {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}
    {e : Equations idx} (S : Skin ℂ e) (z : S.Z.A →ₐ[S.E] ℂ)
    (ha : AlgebraicIndependent ℚ ((z ∘ S.Z.b) ∘ idx)) : Function.Injective z := by
  have ha' := (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ S.E).mp ha
  let F := z.comp (IsScalarTower.toAlgHom S.E (e.U S.E) S.Z.A)
  let G := F.comp (IsScalarTower.toAlgHom S.E (MvPolynomial σ S.E) (e.U S.E))
  have he : G = MvPolynomial.aeval ((z ∘ S.Z.b) ∘ idx) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    change z (algebraMap (e.U S.E) S.Z.A (e.param S.E j)) = z (S.Z.b (idx j))
    rw [S.Z.parameters]
  have hi : Function.Injective G := he.symm ▸ ha'
  apply finite_injective (R := e.U S.E) z.toRingHom
  exact localization_injective (Submonoid.powers (e.D.map (algebraMap ℤ S.E))) F.toRingHom hi

/-- In particular the analytic lift of the center has a generic image
on every selected component whose parameters are independent. -/
theorem center_injective {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}
    {e : Equations idx} {S : Skin ℂ e} {x : ι → ℂ} {K err : ℝ}
    (L : ArchSheet S x K err) (ha : AlgebraicIndependent ℚ (x ∘ idx)) :
    Function.Injective (L.point (x ∘ idx)) := by
  apply skin_injective S
  have hx : x ∘ idx ∈ omega (x ∘ idx) K := Metric.mem_ball_self (Real.exp_pos _)
  have he : (L.point (x ∘ idx) ∘ S.Z.b) ∘ idx = x ∘ idx := funext (L.lift _ hx)
  rwa [he]

end AbsoluteHodge.Bridge.SeedRetention
