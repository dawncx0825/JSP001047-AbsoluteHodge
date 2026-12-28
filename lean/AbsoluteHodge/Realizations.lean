module

public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import AbsoluteHodge.Embeddings

/-! # Geometric étale coordinates, integral lattices, and Tate factors -/
public section
namespace AbsoluteHodge

open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups MumfordTate Arith.Local
open scoped nonZeroDivisors

variable {k : Type} [Field k] [Algebra ℚ k]

theorem same_restriction [IsAlgClosed k] {i : k →ₐ[ℚ] ℂ} {σ τ : GalC}
    (h : σ.toRingHom.comp i.toRingHom = τ.toRingHom.comp i.toRingHom) :
    galCRes σ = galCRes τ := by
  let : IsAlgClosed i.fieldRange :=
    IsAlgClosed.of_ringEquiv k _ i.equivFieldRange.toRingEquiv
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change (galRes (galCEqv σ) x : ℂ) = (galRes (galCEqv τ) x : ℂ)
  rw [coe_galRes, coe_galRes, galCEqv_apply, galCEqv_apply]
  have hx : IsAlgebraic ℚ (x : ℂ) := mem_algebraicClosure_iff.mp x.2
  have hmem : (x : ℂ) ∈ i.fieldRange :=
    hx.isIntegral.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _)
  obtain ⟨a, ha⟩ := hmem
  rw [← ha]
  exact DFunLike.congr_fun h a

/-- The Tate factor only depends on the two embeddings of the ground field. -/
@[expose] noncomputable def twistFactor (p : Nat.Primes) (j : ℕ) (σ : GalC) : ℚ_[p] :=
  ((cycQ p (galCRes σ)).val : ℚ_[p]) ^ j

theorem twistFactor_independent [IsAlgClosed k] {i : k →ₐ[ℚ] ℂ} {σ τ : GalC}
    (h : σ.toRingHom.comp i.toRingHom = τ.toRingHom.comp i.toRingHom)
    (p : Nat.Primes) (j : ℕ) :
    twistFactor p j σ = twistFactor p j τ := by
  unfold twistFactor
  rw [same_restriction h]

omit [Algebra ℚ k] in
section
variable (X : Cell (SchFT k)) (s : (Sp k).pt ℂ) (a : ℤ)

/-- The single integer works in the actual inverse limit lattices.
No torsion-free hypothesis on integral cohomology is used. -/
theorem common_integral_lift [Cell.HBFinite] (v : X.HB s ℚ a) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ l : Nat.Primes, ∃ z : X.ETZ l a,
      D • X.BET s l a v = (X.etTower l a).toRat z := by
  let : IsLocalizedModule ℤ⁰ (X.castB s a ℤ ℚ) :=
    (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).mpr (X.isBaseChange_castB s a ℤ ℚ)
  obtain ⟨⟨x,d⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ (X.castB s a ℤ ℚ) v
  change (d : ℤ) • v = X.castB s a ℤ ℚ x at h
  refine ⟨d, nonZeroDivisors.ne_zero d.property, fun l => ⟨X.BETZ s l a x, ?_⟩⟩
  rw [← map_zsmul, h, X.BET_castB]

theorem BET_injective [ArtinKit] [IsAlgClosed k] (p : Nat.Primes) :
    Function.Injective (X.BET s p a) := by
  intro v w h
  let b := Module.Free.chooseBasis ℚ (X.HB s ℚ a)
  apply b.ext_elem
  intro j
  let f := (Algebra.linearMap ℚ ℚ_[p]).comp (b.coord j)
  have he := X.isBaseChange_BET s p a
  have eq := congrArg (he.lift f) h
  rw [he.lift_eq, he.lift_eq] at eq
  exact (algebraMap ℚ ℚ_[p]).injective eq

end

end AbsoluteHodge
