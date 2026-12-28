module
public import Bridge.KernelEndpoint

/-! A full-fiber arithmetic comparison suffices. The primitive quotient
is an arithmetic morphism, and eventual statements on the logarithmic
cover yield witnesses on arbitrarily small sectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter
open OAI.NumberTheory.Transcendence IteratedPeriods Betti
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix Disk Disk.Shore RankTest RankTest.Tate
set_option maxHeartbeats 2100000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a) (X : HodgeSystem 2 W (I × Unit))
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "D₀" => A.Q.H
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C

def FullAr (sp : Before (i := i) A) (z : ℂ) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
      (r : (C₀).W.Route ((C₀).W.loc ((T₀).atZ (D₀).zero z)) ((C₀).W.loc ((T₀).atZ (D₀).zero z))),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      ((V₀).tr ((T₀).atZ (D₀).zero z) ((T₀).atZ (D₀).zero z) r).val *
        (specialized M b e sp).map (algebraMap ℚ ℚ_[2]) =
        (specialized M b e sp).map (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val

theorem project_ar {sp : Before (i := i) A} {z : ℂ} (h : FullAr b e A X sp z) :
    Ar b e A X sp z := by
  intro σ k r hr
  rw [special_product,Matrix.map_mul,← Matrix.mul_assoc,A.B.out.ar,
    Matrix.mul_assoc,h σ k r hr,Matrix.mul_assoc]

variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)

theorem often_of_imaginary {P : Before (i := i) A → ℂ → Prop}
    (h : ∀ᶠ y : ℝ in atTop, ∀ hx, NearSpecial A (actual e A N (Complex.I*y) hx) (Complex.I*y) →
      P (actual e A N (Complex.I*y) hx) (Complex.I*y)) :
    FrequentlyOnTube e A N P := by
  intro δ hd
  obtain ⟨y,hy,gt⟩ := (h.and (eventually_gt_atTop (threshold δ))).exists
  refine ⟨Complex.I*y,(mem_sector_iff hd _).mpr ?_,hy⟩
  simpa using gt

theorem often_of_comap {P : Before (i := i) A → ℂ → Prop}
    (h : ∀ᶠ z in comap Complex.im atTop, ∃ hx, P (actual e A N z hx) z) :
    FrequentlyOnTube e A N P := by
  have t : Tendsto (fun y : ℝ => Complex.I*y) atTop (comap Complex.im atTop) := by
    have hI : Complex.im ∘ (fun y : ℝ => Complex.I*y) = id := by
      funext y
      simp
    rw [tendsto_comap_iff,hI]
    exact tendsto_id
  apply often_of_imaginary e A N
  filter_upwards [t.eventually h] with y hy
  obtain ⟨hx,hp⟩ := hy
  exact fun _ _ => hp

theorem ar_of_full {N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d}
    (h : ∀ᶠ z in comap Complex.im atTop, ∃ hx, FullAr b e A X (actual e A N z hx) z) :
    FrequentlyOnTube e A N (Ar b e A X) := by
  apply often_of_comap e A N
  filter_upwards [h] with z hz
  obtain ⟨hx,eq⟩ := hz
  exact ⟨hx,project_ar b e A X eq⟩

#print axioms project_ar
#print axioms ar_of_full
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
