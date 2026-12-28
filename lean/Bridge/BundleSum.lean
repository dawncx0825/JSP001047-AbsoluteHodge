module
public import Bridge.BundlePieces
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

variable {I X V : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace V]
    {Y : I → Type} [∀ i, TopologicalSpace (Y i)] {m : ℤ}

def jointly (p : I → C(V,X)) (m : ℤ) : Prop :=
  Function.Injective (∑ i, pullH ℚ (p i) m : cohom ℚ X m →ₗ[ℚ] cohom ℚ V m)

theorem test_joint (hm : m ≠ 0) (p : I → C(V,X)) (f : ∀ i, C(Y i,X))
    (inj : Function.Injective (fun x i => pullH ℚ (f i) m x)) (u : ∀ i, C(Y i,V))
    (eq : ∀ i, (p i).comp (u i) = f i)
    (off : ∀ i j, j ≠ i → ∃ x, (p j).comp (u i) = .const _ x) :
    jointly p m := by
  classical
  have read (x : cohom ℚ X m) (i : I) :
      pullH ℚ (u i) m ((∑ j, pullH ℚ (p j) m) x) = pullH ℚ (f i) m x := by
    rw [LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
    · rw [← pullH_comp_apply,eq]
    · intro j _ ne
      obtain ⟨y,h⟩ := off i j ne
      have : Subsingleton (cohom ℚ Unit m) := cohom_subsingleton_unit hm
      rw [← pullH_comp_apply,h,show ContinuousMap.const (Y i) y =
        (ContinuousMap.const Unit y).comp (.const _ ()) by rfl,
        pullH_comp_apply,Subsingleton.elim (pullH _ _ _ x) 0,map_zero]
    · simp
  intro x y e
  apply inj
  funext i
  exact ((read x i).symm.trans (congrArg (pullH ℚ (u i) m) e)).trans (read y i)

theorem jointly_comp {A : Type} [TopologicalSpace A] (p : I → C(V,X))
    (t : C(A,V)) (inj : Function.Injective (pullH ℚ t m)) (h : jointly p m) :
    jointly (fun i => (p i).comp t) m := by
  intro x y e
  apply h
  apply inj
  simpa only [LinearMap.sum_apply,map_sum,pullH_comp_apply] using
    (show (∑ i, pullH ℚ ((p i).comp t) m) x = (∑ i, pullH ℚ ((p i).comp t) m) y from e)

#print axioms test_joint
#print axioms jointly_comp
end AbsoluteHodge.Bridge.Affine

