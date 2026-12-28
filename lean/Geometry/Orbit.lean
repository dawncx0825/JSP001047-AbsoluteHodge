module

public import Geometry.Chosen
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanEt
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanEt
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-! From persistence on the given branch to the full arithmetic orbit.
The route at which comparison is used may differ from the chosen route. -/

public section
namespace AbsoluteHodge
open Matrix OAI.NumberTheory.Transcendence Groups Curves Arith.Local
open MumfordTate.Spec MumfordTate.Spec.View MumfordTate.Spec.Patch

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
  {n : Type} [DecidableEq n] [Fintype n] {X : V.Pan n} {B : Matrix n n ℂ}
  {K : Type} [Field K] [Algebra K ℂ]
  {R : Type} [CommRing R] {s : R →+* ℂ}

theorem chosen_tracks (pure : PureFor X 0 B) (Z : Obs a n)
    (hZ : Z.F = fun x γ => X.F (.hod x γ))
    (hd : DenseRange (algebraMap K ℂ))
    (isol : IsolatedHodge Z K)
    (b : Route a) (hx : AlgebraicIndependent K b.1.val)
    (v : n → ℂ) (hh : Holds X b v) : Tracks X v := by
  have hr := (holds_iff.mp hh).1
  have h : v ∈ Z.F b.1 b.2 0 := by
    rw [hZ]
    exact ((pure.still b.2).fixed hr).mp (holds_iff.mp hh).2
  have lasts := chosen_persistent Z K hd isol b.1 hx b.2 v hh.coords h
  apply pure.tracks
  intro c
  refine holds_iff.mpr ⟨hr, ((pure.still c.2).fixed hr).mpr ?_⟩
  change v ∈ X.F (.hod c.1 c.2) 0
  simpa only [hZ] using lasts c.1 c.2

theorem finite_arithmetic_orbit {x : DOpen f} {γ : πpath a x} {d : GalAt s → V.Γ}
    (hc : ContinuousEt X) (ht : Compared (specialize X γ d)) (hg : Generates d)
    (p : Nat.Primes) (v : n → ℂ) (h : Tracks X v) :
    (Set.range fun g => (X.T (.et p g)).val *ᵥ v).Finite := by
  have hfix : ∀ g ∈ zIdentityComponent (envelope X p), g.val *ᵥ v = v :=
    fun _ hmem => Tracks.fixed_move (X := X) (e := .x) p h hc ht hg hmem
  have hf := View.finite_move (n := n) .x v (G := envelope X p) hfix
  refine hf.subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨X.T (.et p g), subset_zSubgroupClosure _ ⟨g,rfl⟩, rfl⟩

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

theorem chosen_padic_orbit (pure : PureFor X 0 B) (Z : Obs a n)
    (hZ : Z.F = fun x γ => X.F (.hod x γ))
    (hd : DenseRange (algebraMap K ℂ))
    (isol : IsolatedHodge Z K)
    (b : Route a) (hx : AlgebraicIndependent K b.1.val)
    (u : n → ℚ) (hh : Holds X b (vecMap (algebraMap ℚ ℂ) u))
    {x : DOpen f} {γ : πpath a x} {d : GalAt s → V.Γ}
    (ht : Compared (specialize X γ d)) (hg : Generates d)
    (p : Nat.Primes) {A : Type*} (ρ : A → GL n ℚ_[p])
    (hr : ∀ g, ∃ y, GeneralLinearGroup.map (stdEmb p) (ρ g) = X.T (.et p y)) :
    (Set.range fun g => (ρ g).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u).Finite := by
  have tr := chosen_tracks pure Z hZ hd isol b hx _ hh
  have hf := finite_arithmetic_orbit pure.et ht hg p _ tr
  apply Set.Finite.of_finite_image (f := vecMap (stdEmb p)) _ (vecMap_injective _).injOn
  apply hf.subset
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := hr g
  refine ⟨y,?_⟩
  dsimp only
  rw [vecMap_mulVec, vecMap_vecMap,
    Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ), ← hy]
  rfl

end AbsoluteHodge
