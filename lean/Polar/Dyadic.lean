module
public import Polar.Scalar
public import Polar.Germ
public import Polar.RealForm
public import Polar.LocalOrbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Tensor

/-! Polarized fixed-vector argument for an actual Plate realization. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V)

/-- A perfect pairing meeting the two compatibility conditions needed
for the inverse tensor and the contraction row. -/
structure Duality where
  form : V ≃ₗ[ℚ] Dual ℚ V
  orth : ∀ u ∈ X.F 0, ∀ v ∈ X.F 1, extended ℂ form.toLinearMap u v = 0
  iso : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ u v,
    extended ℚ_[2] form.toLinearMap (X.ρ g u) (X.ρ g v) =
    extended ℚ_[2] form.toLinearMap u v

/-- Positivity is imposed on real classes in step zero. -/
structure Polarization extends Duality X where
  symm : ∀ u v, form u v = form v u
  pos : ∀ y ∈ X.F 0, changeV (starRingEnd ℂ) y = y → y ≠ 0 →
    0 < (extended ℂ form.toLinearMap y y).re

variable {X} (B : Duality X)

theorem Duality.iso_complex :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ u v,
      extended ℂ B.form.toLinearMap (X.rhoC g u) (X.rhoC g v) =
      extended ℂ B.form.toLinearMap u v := by
  filter_upwards [B.iso] with g hg u v
  induction u using induction_changeV dy with
  | add => simp [*]
  | smul => simp [*]
  | changeV x =>
    induction v using induction_changeV dy with
    | add => simp only [map_add, *]
    | smul => simp only [map_smul, *]
    | changeV y =>
      simp only [rhoC_changeV, extended_apply, ← changeV_ext₂, aug_changeV]
      exact congrArg dy (hg x y)

theorem Duality.coeval_fixed :
    letI := X.finite
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      (X.tensor X).rhoC g (emb ℂ (coevaluation B.form)) = emb ℂ (coevaluation B.form) := by
  have := X.finite
  filter_upwards [B.iso] with g hg
  let a := coevaluation B.form
  have hf : (X.tensor X).ρ g (emb ℚ_[2] a) = emb ℚ_[2] a := by
    change cross ℚ_[2] V V (TensorProduct.map (X.ρ g) (X.ρ g)
      ((cross ℚ_[2] V V).symm (emb ℚ_[2] a))) = _
    rw [map_eq_of_tug_linear _ (extended_inverse ℚ_[2] B.form) _ hg,
      LinearEquiv.apply_symm_apply]
  simpa only [← rhoC_changeV, changeV_emb] using congrArg (changeV dy) hf

theorem Duality.annihilate {v : V} (hv : emb ℂ v ∈ X.F 0) :
    X.F 1 ≤ (BC.row (B.form v)).ker := by
  intro y hy
  have h := B.orth _ hv y hy
  rw [extended_row] at h
  exact h

/-- The part of FloatRule used for a single realization, without assuming
that the whole dyadic representation is semisimple. -/
def Contractions (Y : Rzn V) : Prop :=
  ∀ a : V ⊗[ℚ] V, (∀ᶠ g in 𝓝 1, (Y.tensor Y).rhoC g (emb ℂ a) = emb ℂ a) →
    ∀ e : Dual ℚ V, Y.F 1 ≤ (BC.row e).ker →
    ∃ P : Submodule ℚ V,
      (∀ S : Submodule ℂ (ℂ ⊗[ℚ] V), P.baseChange ℂ ≤ S ↔
        ∀ᶠ g in 𝓝 1, Y.rhoC g (emb ℂ (tug e a)) - emb ℂ (tug e a) ∈ S) ∧
      P.baseChange ℂ ≤ Y.F 0 ∧
      (Disjoint (P.baseChange ℂ) (Y.F 1) → P ≠ ⊥ →
        ∃ y ∈ P.baseChange ℂ, y ≠ 0 ∧ ∀ᶠ g in 𝓝 1, Y.rhoC g y = y)

/-- Only the orbit differences must lie in the region where the pairing
has the required sign. In particular, the whole middle pairing can be
used even if only its primitive restriction is definite. -/
theorem Duality.fixed_in (D : Duality X) (rule : Contractions X) (v : V)
    (hv : emb ℂ v ∈ X.F 0) (U : Submodule ℂ (ℂ ⊗[ℚ] V))
    (hu : ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) - emb ℂ v ∈ U)
    (hp : ∀ y ∈ U, y ∈ X.F 0 → changeV (starRingEnd ℂ) y ∈ X.F 0 → y ≠ 0 →
      extended ℂ D.form.toLinearMap (changeV (starRingEnd ℂ) y) y ≠ 0) :
    ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = emb ℂ v := by
  have := X.finite
  obtain ⟨P, hull, le, find⟩ := rule _ D.coeval_fixed _ (D.annihilate hv)
  rw [tug_coevaluation] at hull
  let c := changeV (V := V) (starRingEnd ℂ)
  have hc : ∀ v : V, c ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v := changeV_emb _
  refine fixed_of_polarized_hull (A := fun g => X.rhoC g) (F₁ := X.F 1)
    (c := c) hull le (fun hd hn => find hd ?_) (fun _ hy => conj_mem_baseChange c hc P hy)
    D.orth (fun y hy => hp y ((hull U).mpr hu hy)) D.iso_complex
  intro h
  apply hn
  simp [h]

theorem Polarization.locally_fixed (pol : Polarization X) (rule : Contractions X)
    (v : V) (hv : emb ℂ v ∈ X.F 0) :
    ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = emb ℂ v := by
  apply pol.toDuality.fixed_in rule v hv ⊤ (Eventually.of_forall fun _ => Submodule.mem_top)
  intro y _ hy hcy hn
  exact conj_pair_ne_zero _ (conj_involutive _ (changeV_emb _)) _
    (extended_symm ℂ pol.form.toLinearMap pol.symm) _ pol.pos hy hcy hn

theorem finite_of_local {H : Subgroup (GalAbs ℚ)} (hH : X.Acts H) (v : V)
    (h : ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = emb ℂ v) :
    (Set.range (fun g : H => X.ρ g.val (emb ℚ_[2] v))).Finite := by
  refine subgroup_orbit_finite_of_change (H := H) (r := fun g => X.ρ g)
    (s := fun g => X.rhoC g) (i := changeV dy) (x := emb ℚ_[2] v)
    (fun _ _ ha hb => by rw [hH ha hb]; rfl) (changeV_injective dy)
    (Eventually.of_forall fun g => X.rhoC_changeV g _) ?_
  rw [changeV_emb]
  exact h

theorem Polarization.finite_orbit (pol : Polarization X) (rule : Contractions X)
    {H : Subgroup (GalAbs ℚ)} (hH : X.Acts H) (v : V) (hv : emb ℂ v ∈ X.F 0) :
    (Set.range (fun g : H => X.ρ g.val (emb ℚ_[2] v))).Finite :=
  finite_of_local hH v (pol.locally_fixed rule v hv)

end AbsoluteHodge.Polar
