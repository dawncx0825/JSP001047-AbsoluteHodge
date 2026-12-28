module
public import Polar.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal

/-! Twisted degree and its comparison with the geometric dyadic action. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

abbrev weightZero := (X.realizeN b (2 * (p : ℤ))).twist p

theorem eligible_weightZero : (weightZero X b p).Eligible :=
  (X.realizeN_eligible b _).twist p

theorem acts_weightZero : (weightZero X b p).Acts (fixer b) :=
  (X.realizeN_acts_fixer b _).twist p

theorem hodge_weightZero {v} (hv : emb ℂ v ∈ (X.realizeN b (2 * (p : ℤ))).F p) :
    emb ℂ v ∈ (weightZero X b p).F 0 := by
  simpa only [weightZero, twist_F, zero_add] using hv

/-- Transfer the finite orbit to the action defined by geometric transport,
including the Tate factor, on the full stabilizer of the given point. -/
theorem to_gact (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (h : (Set.range (fun g : fixer b =>
      (weightZero X b p).ρ g.val (emb ℚ_[2] v))).Finite) :
    (Set.range (fun g : fixer b => cycl₂ g.val ^ (p : ℤ) •
      (X.gact b ℚ_[2] g.val).slice (2*(p:ℤ))
        (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)))).Finite := by
  refine (h.image (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)))).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨_, ⟨g,rfl⟩, ?_⟩
  simp only [weightZero, twist_ρ, LinearMap.smul_apply, map_smul, X.inflateN_realizeN_ρ]

end AbsoluteHodge.Polar
