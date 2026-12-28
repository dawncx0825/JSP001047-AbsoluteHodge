module

public import Geometry.Marked
public import Geometry.CDK
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IThin
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IInterpolation
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.IGlobal

/-! Persistence at a specified generic point, using one equation per
bounded integral level, not avoidance of arbitrary complex equations. -/

public section
namespace AbsoluteHodge
open Matrix OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Patch Curves

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : baseOpen f}
  {n : Type} [DecidableEq n] [Fintype n]
  (X : Obs a n) (K : Type) [Field K] [Algebra K ℂ]

theorem level_equation (b : ℝ) :
    ∃ P : MvPolynomial (Fin r) ℂ, P ≠ 0 ∧ ∀ y ∈ X.level b, P.eval y = 0 := by
  have hopen : IsOpen (baseOpen f) := isOpen_ne_fun f.continuous_eval continuous_const
  exact interpolate f (fun _ ⟨hx,_⟩ => hx) (X.level_thin hopen) (X.fills local_cdk)

theorem chosen_persistent (hd : DenseRange (algebraMap K ℂ))
    (isol : IsolatedHodge X K)
    (x : baseOpen f) (hx : AlgebraicIndependent K x.val)
    (γ : πpath a x) (v : n → ℂ) (hrat : ∀ j, ∃ q : ℚ, ↑q = v j)
    (h : v ∈ X.F x γ 0) : X.Persistent v := by
  by_contra hn
  choose q hq using hrat
  obtain ⟨d,hd',k,hk⟩ := clear_denoms q
  let w := (d : ℂ) • v
  let b := (star w ⬝ᵥ X.B.Q *ᵥ w).re
  have hm : x.val ∈ X.level b := by
    refine ⟨x.property,γ,w,⟨?_,le_rfl,?_⟩,Submodule.smul_mem _ _ h⟩
    · exact fun j => ⟨k j,by rw [hk,hq];rfl⟩
    · exact fun hp => hn (fun y δ => (Submodule.smul_mem_iff _ hd').mp (hp y δ))
  obtain ⟨P,hP,hv⟩ := level_equation X b
  exact hP (generic_avoids_level K hx (slice_density K hd (marked_slices X K isol b) hm) P hv)

end AbsoluteHodge
