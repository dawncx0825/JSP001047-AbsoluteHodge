module
public import Bridge.RelativeLoops
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
variable (A B D : Data ι R)

def coeff (u : Option ι → R[X]) (i : Option ι) :=
  interpolant (component A i) (component B i) (component D i) (u i)

structure Program (u : Option ι → R[X]) (s : R →ₐ[ℚ] ℂ) (U : Set (Space ι))
    {x : U} {m : ℕ} (γ : Fin m → πpath x x) where
  b : Bubble ι
  k : ℕ
  cap : Prescribed (atPoint s A) (atPoint s B) (atPoint s D) b k γ
  r : ℚ[X]
  unit : (r * scaled k b.Q).eval 1 = 1
  identity : ∀ i, coeff A B D u i = r.map (algebraMap ℚ R) * poly A B D b k i

variable (s : R →ₐ[ℚ] ℂ) {U : Set (Space ι)} {x : U} {m : ℕ} (γ : Fin m → πpath x x)

theorem program (ho : IsOpen U) :
    ∃ u, Nonempty (Program A B D u s U γ) := by
  obtain ⟨b,h⟩ := exists_prescribed (atPoint s A) (atPoint s B) (atPoint s D) ho γ
  obtain ⟨k,hk⟩ := h.exists
  obtain ⟨r,t,e⟩ := normalizer b k hk.2.1 hk.2.2.1
  choose u hu using fun i => normalize_top (component A i) (component B i)
    (component D i) (component (b.P,b.R) i) b.Q k e
  exact ⟨u,⟨⟨b,k,hk,r,by rw [e];simp,hu⟩⟩⟩

variable {A B D s γ} {u : Option ι → R[X]} (p : Program A B D u s U γ)

def Program.factor := (p.r * scaled p.k p.b.Q).map (algebraMap ℚ ℂ)

theorem Program.unit_one : p.factor.eval 1 = 1 := by
  have he := eval_map_apply (p := p.r * scaled p.k p.b.Q) (algebraMap ℚ ℂ) 1
  rw [p.unit,map_one] at he
  exact he

theorem Program.value_at {z : ℂ} (hz : regular p.b p.k z) (i : Option ι) :
    eval₂ (s : R →+* ℂ) z (coeff A B D u i) = p.factor.eval z *
      component (curve (atPoint s A) (atPoint s B) (atPoint s D) p.b p.k z) i := by
  have e : aeval z (scaled p.k p.b.Q) = aeval (zoom p.k z) p.b.Q := by
    rw [scaled,aeval_comp];simp [zoom,map_ofNat]
  have h := (div_eq_iff (show aeval z (scaled p.k p.b.Q) ≠ 0 from e.symm ▸ hz)).mp
    (value s A B D p.b p.k hz i)
  rw [p.identity,eval₂_mul,eval₂_map,s.comp_algebraMap,h,Program.factor,Polynomial.eval_map,eval₂_mul]
  rw [aeval_def]
  ring

#print axioms program
#print axioms Program.value_at
end AbsoluteHodge.Bridge.Affine.Pencil
