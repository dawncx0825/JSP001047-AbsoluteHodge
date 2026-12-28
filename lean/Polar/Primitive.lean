module
public import Polar.Middle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-! Compare middle Poincaré duality on rational Betti vectors with
integration on primitive harmonic representatives. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology ComplexOrder Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)
  (hp : X.Proj) (hd : X.Dim (2*p))

local notation "C" => X.scene (arch b)
local notation "S" => X.pt (arch b)
local notation "m" => (2*(p:ℤ))
local notation "M" => ℂ ⊗[ℚ] DG.slice (Betti S ℚ) m

theorem pd_extended (x y : M) :
    extended ℂ (middleDuality X b p hp hd).form.toLinearMap x y =
      X.pd hp (arch b) ℂ (inflateN S ℂ m x).val (inflateN S ℂ m y).val := by
  induction x using induction_emb with
  | add => simp [*]
  | smul => simp [*]
  | emb u =>
    induction y using induction_emb with
    | add => simp [*]
    | smul => simp [*]
    | emb v =>
      rw [extended_apply, ext₂_emb, aug_emb, inflateN_emb, inflateN_emb]
      exact (X.pd_coeff hp (arch b) (algebraMap ℚ ℂ) u.val v.val).symm

theorem inflate_conj (x : M) :
    (inflateN S ℂ m (changeV (starRingEnd ℂ) x)).val =
      bCoeff S (starRingEnd ℂ).toAddMonoidHom (inflateN S ℂ m x).val := by
  rw [coe_inflateN, coe_inflateN, ← changeV_baseChange, inflate_changeV]

include hp in
theorem filtered_period (x : M) (hx : x ∈ (weightZero X b p).F 0) {u}
    (e : (C).per u = (inflateN S ℂ m x).val) :
    u ∈ ((C).dRF p).hIm := by
  rw [weightZero, twist_F, zero_add] at hx
  rw [← (X.dRF_tracks _ hp p).mem, e]
  exact (X.mem_realizeN_F b m p x).mp hx

include hd in
private theorem trace_period (u) (h) :
    X.trace hp _ ℂ ((C).per ((C).dR.cl u h)) = (C).integral u.val := by
  rw [QP.trace_eq]
  exact (C).orientation.classic_per (hd.rdim _) h

/-- The sole kernel comparison here is analytic primitivity. Hodge type,
the pairing and its nonvanishing are derived in the given realization. -/
theorem primitive_test [CompactSpace (X.space.pt (arch b))]
    (k : Kahler (C)) (y : M)
    (hy : y ∈ (weightZero X b p).F 0)
    (hcy : changeV (starRingEnd ℂ) y ∈ (weightZero X b p).F 0)
    (hne : y ≠ 0)
    (primitive : ∀ u, (C).per u =
      (inflateN S ℂ m (changeV (starRingEnd ℂ) y)).val → k.LHom.H u = 0) :
    extended ℂ (middleDuality X b p hp hd).form.toLinearMap
      (changeV (starRingEnd ℂ) y) y ≠ 0 := by
  obtain ⟨u, e⟩ := (C).per_bijective.surjective
    (inflateN S ℂ m (changeV (starRingEnd ℂ) y)).val
  have ebar : (C).per ((C).dRBar.H u) = (inflateN S ℂ m y).val := by
    rw [Stage.per_dRBar, e]
    erw [← inflate_conj X b p]
    have h := conj_involutive (V := (Betti S ℚ).slice m)
      (changeV (starRingEnd ℂ)) (changeV_emb _) y
    rw [h]
  have hu : k.Prim p p u := by
    refine ⟨fun t => ?_, ⟨(p : ℤ), rfl⟩, ?_,
      filtered_period X b p hp _ hcy e, filtered_period X b p hp _ hy ebar, primitive u e⟩
    · rw [hd.cdim]; omega
    · rw [← two_mul]
      apply (C).per_bijective.injective
      rw [← DG.Hom.part_apply₀, e]
      exact (DG.mem_slice.mp (inflateN S ℂ m _).2).eq
  have un : u ≠ 0 := by
    intro h
    apply hne
    apply (injective_iff_map_eq_zero _).mp (inflateN_injective S ℂ m)
    apply Subtype.ext
    rw [← ebar, h, map_zero, map_zero]
    rfl
  rw [pd_extended, ← e, ← ebar, X.pd_eq]
  erw [← Stage.per_dRCup]
  have h := k.trace_cup (fun z => X.trace hp _ ℂ ((C).per z))
    (trace_period X b p hp hd) u u
  rw [h]
  exact right_ne_zero_of_mul (ne_of_gt (hu.pos un))

end AbsoluteHodge.Polar
