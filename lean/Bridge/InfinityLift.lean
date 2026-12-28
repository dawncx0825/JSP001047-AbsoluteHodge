module
public import Bridge.SharpOne

/-! Lift a class on the total affine pencil from its ambient variety.
Use the complement of the fiber at infinity and the exact sequences
with supports. Only surjectivity and the higher injection are needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
set_option maxHeartbeats 1200000

theorem lift_pencil {P X U V : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace V]
    (j : C(U,P)) (k : C(V,X)) (f : C(P,X)) (g : C(U,V))
    (w : f.comp j = k.comp g) (m : ℤ)
    (op : Surjective (pullH ℚ g m))
    (onto : Surjective (relPullH ℚ j k f g w m))
    (higher : Injective (relPullH ℚ j k f g w (m+1))) :
    Surjective (pullH ℚ f m) := by
  intro x
  obtain ⟨u,hu⟩ := op (pullH ℚ j m x)
  have z : δH ℚ k (show m + 1 = m + 1 from rfl) u = 0 := by
    apply higher
    rw [map_zero,relPullH_δH,hu]
    exact (exact_pullH_δH ℚ j rfl).apply_apply_eq_zero x
  obtain ⟨y,rfl⟩ := (exact_pullH_δH ℚ k rfl u).mp z
  have a : pullH ℚ j m (x - pullH ℚ f m y) = 0 := by
    rw [map_sub,← pullH_comp_apply,w,pullH_comp_apply,hu,sub_self]
  obtain ⟨v,hv⟩ := (exact_πH_pullH ℚ j m _).mp a
  obtain ⟨r,rfl⟩ := onto v
  refine ⟨πH ℚ k m r + y,?_⟩
  rw [map_add,← πH_relPullH ℚ j k f g w,hv,sub_add_cancel]

#print axioms lift_pencil
end AbsoluteHodge.Bridge.Affine.Pencil
