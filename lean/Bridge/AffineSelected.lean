module
public import Bridge.AffineHall

/-! Freeze algebraic coordinates over a finite extension of the rationals. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open scoped Common.Analytic TensorProduct
open MvPolynomial
set_option maxHeartbeats 900000
variable {n : ℕ} (f : Parameters n) (s : Localization.Away f →+* ℂ) (J : Finset (Fin n))

def Selected (W : Hall) (ρ : Localization.Away f →+* W.A) : Prop :=
  W.a.toRingHom.comp ρ = s ∧
  (∀ y : W.Pt, ∀ i ∈ J, pointCoords f (y.toRingHom.comp ρ) i = pointCoords f s i) ∧
  Function.Injective (fun y : W.Pt => y.toRingHom.comp ρ)

set_option backward.isDefEq.respectTransparency false in
theorem select_coordinates (r : Localization.Away f) (hr : s r ≠ 0)
    (hJ : ∀ i ∈ J, pointCoords f s i ∈ Set.range (algebraMap qbar ℂ)) :
    ∃ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E)
      (σ : Type) (_ : Fintype σ) (Q : MvPolynomial σ E) (x : σ → ℂ)
      (hx : IsUnit (eval₂Hom (algebraMap E ℂ) x Q))
      (ρ : Localization.Away f →+* Localization.Away Q),
      IsUnit (ρ r) ∧ Selected f s J (affineHall Q x hx) ρ := by
  let S := Set.range fun i : ↥J => pointCoords f s i.val
  let E := IntermediateField.adjoin ℚ S
  have fin : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := hJ i i.property
    change IsIntegral ℚ (pointCoords f s i.val)
    rw [← ht]
    exact (mem_algebraicClosure_iff.mp t.property).isIntegral
  let σ := {i : Fin n // i ∉ J}
  let x : σ → ℂ := fun i => pointCoords f s i.val
  let c (i : Fin n) (hi : i ∈ J) : E :=
    ⟨pointCoords f s i, IntermediateField.subset_adjoin ℚ S ⟨⟨i,hi⟩,rfl⟩⟩
  let a : Fin n → MvPolynomial σ E :=
    fun i => if hi : i ∈ J then C (c i hi) else X ⟨i,hi⟩
  let u := eval₂Hom (algebraMap ℚ (MvPolynomial σ E)) a
  let w := eval₂Hom (algebraMap E ℂ) x
  have hu : w.comp u = s.comp (algebraMap (Parameters n) (Localization.Away f)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (Subsingleton.elim ((w.comp u).comp C)
        ((s.comp (algebraMap (Parameters n) (Localization.Away f))).comp C)) r
    · intro i
      change w (u (X i)) = pointCoords f s i
      rw [show u (X i) = a i from eval₂Hom_X' ..]
      unfold a
      split
      · exact eval₂Hom_C ..
      · exact eval₂Hom_X' ..
  have hx : IsUnit (w (u f)) := by
    change IsUnit (w.comp u f)
    rw [hu]
    exact (IsLocalization.Away.algebraMap_isUnit f).map s
  obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj f r
  have hwb : IsUnit (w (u b)) := by
    change IsUnit ((w.comp u) b)
    rw [hu,RingHom.comp_apply,← hb,map_mul,map_pow]
    exact (isUnit_iff_ne_zero.mpr hr).mul (((IsLocalization.Away.algebraMap_isUnit f).map s).pow k)
  let Q := u f * u b
  let L := algebraMap (MvPolynomial σ E) (Localization.Away Q)
  have hL : IsUnit (L (u f) * L (u b)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit Q
  let ρ : Localization.Away f →+* Localization.Away Q := IsLocalization.Away.lift f (g := L.comp u) (isUnit_of_mul_isUnit_left hL)
  have app (t : Parameters n) :
      ρ (algebraMap _ (Localization.Away f) t) = L (u t) :=
    IsLocalization.Away.lift_eq ..
  have hQ : IsUnit (w Q) := by unfold Q; rw [map_mul]; exact hx.mul hwb
  refine ⟨E,fin,σ,inferInstance,Q,x,hQ,ρ,?_,?_,?_,?_⟩
  · have e := congrArg ρ hb
    rw [map_mul,app] at e
    exact isUnit_of_mul_isUnit_left (e.symm ▸ (isUnit_of_mul_isUnit_right hL))
  · change (IsLocalization.Away.lift Q hQ).comp ρ = s
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    rw [← hu]
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply,app]
    exact IsLocalization.Away.lift_eq ..
  · intro y i hi
    change y (ρ (algebraMap _ (Localization.Away f) (X i))) = _
    rw [app,show u (X i) = a i from eval₂Hom_X' ..,show a i = C (c i hi) from dite_eq_left hi]
    have hy : y (algebraMap E (Localization.Away Q) (c i hi)) =
        algebraMap E ℂ (c i hi) := y.commutes _
    rw [IsScalarTower.algebraMap_apply E (MvPolynomial σ E)] at hy
    exact hy
  · intro b d he
    refine affine_ext Q b d ?_
    intro i
    have hv := DFunLike.congr_fun he (algebraMap (Parameters n) (Localization.Away f) (X i.val))
    have act : ρ (algebraMap (Parameters n) (Localization.Away f) (X i.val)) = L (X i) := by
      rw [app,
      show u (X i.val) = a i.val from eval₂Hom_X' ..,
      show a i.val = X i from dite_eq_right i.property]
    change b (ρ (algebraMap _ (Localization.Away f) (X i.val))) = d (ρ (algebraMap _ (Localization.Away f) (X i.val))) at hv
    rw [act] at hv
    exact hv

end AbsoluteHodge.Bridge.Disk

