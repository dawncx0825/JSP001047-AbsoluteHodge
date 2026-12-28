module
public import Bridge.AllSheets
public import Bridge.PostQ
public import Bridge.SubOrbit

/-! Transfer from any number field to a rational realization by extending
a given vector by zero on the other complex components. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate MumfordTate.Spec Cardinal
variable {K : Type} [Field K] [NumberField K] (Y : SchFT K) (j : ℕ)

local notation "sQ" => (Algebra.ofId ℚ ℂ)
local notation "a" => (2*(j:ℤ))

def FiniteColumns (t : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) a t) : Prop :=
  ∀ m : ℕ, ∀ b : (Cell.single Y).Frames t.toRingHom a (Fin m),
    (Set.range (etColumn b two j v)).Finite

theorem zero_extend (s : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) a s)
    (hf : FiniteColumns Y j s v) :
    ∃ u : Betti (Cell.single (postQ Y)) a sQ,
      pullQ (postQ Y) j (toPostQ Y) s u = v ∧
      ∀ t : K →ₐ[ℚ] ℂ, FiniteColumns Y j t (pullQ (postQ Y) j (toPostQ Y) t u) := by
  obtain ⟨u,hu,h0⟩ := exists_postQ Y ℚ a s.toRingHom v
  refine ⟨u,hu,fun t => ?_⟩
  by_cases e : t = s
  · subst t
    rwa [show pullQ (postQ Y) j (toPostQ Y) s u = v from hu]
  have h : pullQ (postQ Y) j (toPostQ Y) t u = 0 := h0 t.toRingHom
    (fun h => e (AlgHom.ext (fun x => DFunLike.congr_fun h x)))
  rw [h]
  intro m b
  apply (Set.finite_singleton 0).subset
  rintro _ ⟨σ,rfl⟩
  change etColumn b two j 0 σ = 0
  unfold etColumn
  rw [map_zero, map_zero, mulVec_zero, smul_zero]

theorem finite_post {n : Type} [Fintype n] [DecidableEq n]
    (r : (Cell.single (postQ Y)).Frames (sQ).toRingHom a n) (X : Sys ⊥ n)
    (hr : ReadsTwist (postQ Y) j r X) (he : X.Etale)
    (u : Betti (Cell.single (postQ Y)) a sQ)
    (hf : ∀ t : K →ₐ[ℚ] ℂ, FiniteColumns Y j t (pullQ (postQ Y) j (toPostQ Y) t u)) :
    (Set.range fun γ => (X.rho two γ).val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun u)).Finite := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  let b (s : K →+* ℂ) (x : n → ℂ) :=
    (toPostQ Y).pullB ℂ a (s := Sp.pt s) (Subsingleton.elim _ (Sp.pt (sQ).toRingHom)) (r.B x)
  have inj : Function.Injective (fun x s => b s x) :=
    (bijective_postQ Y ℂ a).injective.comp r.bijective_B.injective
  refine finite_of_sheets he two _ b inj (fun s => ?_)
  obtain ⟨m,⟨c⟩⟩ := Cell.Frames.Existence.assemblyStep.fin (Cell.single Y) s a
  exact sub_orbit_of_finite (postQ Y) j r X hr (toPostQ Y) s.toRatAlgHom c u
    (hf s.toRatAlgHom m c)

end AbsoluteHodge.Bridge
