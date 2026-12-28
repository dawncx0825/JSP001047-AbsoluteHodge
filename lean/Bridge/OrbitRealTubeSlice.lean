module
public import Bridge.OrbitRealProbeCap

/-! Compare different realizations of a fiber or an open tube by
their image in the product of the ambient with the parameter line. -/
@[expose] public noncomputable section
set_option maxHeartbeats 540000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Betti.Support Set Topology

variable {X Z Y W : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace W]
    {A B : Set X} {f : X → Z} {g : Y → Z}

structure Slice (A : Set X) (f : X → Z) (g : Y → Z) : Prop where
  emb : IsEmbedding (fun x : A => f x.val)
  chart : IsEmbedding g
  image : range g = range (fun x : A => f x.val)

namespace Slice
variable (s : Slice A f g)

def equiv : Y ≃ₜ A :=
  (s.chart.toHomeomorph.trans (Homeomorph.setCongr s.image)).trans s.emb.toHomeomorph.symm

theorem read (y : Y) : f (s.equiv y).val = g y :=
  congrArg Subtype.val (s.emb.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr s.image) (s.chart.toHomeomorph y)))

def chartMap : C(Y,A) := ⟨s.equiv,s.equiv.continuous⟩

theorem abs (j : ℤ) : Function.Bijective (pullH ℚ s.chartMap j) :=
  pullH_bijective _ _ s.equiv.isHomeomorph _

include s in
theorem compare {g' : W → Z} (t : Slice B f g') (i : B ⊆ A)
    (u : C(W,Y)) (eq : ∀ w, g (u w) = g' w)
    (j : ℤ) (bij : Function.Bijective (pullH ℚ u j)) :
    Function.Bijective (pullH ℚ (inc i) j) := by
  have comm : (inc i).comp t.chartMap = s.chartMap.comp u := by
    refine ContinuousMap.ext fun w => s.emb.injective ?_
    exact (t.read w).trans ((eq w).symm.trans (s.read (u w)).symm)
  apply (Function.Bijective.of_comp_iff' (t.abs j) _).mp
  rw [← LinearMap.coe_comp,← pullH_comp,comm,pullH_comp,LinearMap.coe_comp]
  exact bij.comp (s.abs j)

include s in
theorem low {E : Set X} {D : Set Y}
    (h : ∀ (x : A) (y : Y), f x.val = g y → (x.val ∈ E ↔ y ∈ D))
    (j : ℤ) (sub : Subsingleton (subH ℚ D j)) :
    Subsingleton (piece E A j) := by
  have e : s.chartMap ⁻¹' part A E = D := Set.ext fun y => h _ _ (s.read y)
  have hl := subPull_bijective_homeomorph ℚ s.chartMap s.equiv.isHomeomorph (part A E) j
  have : Subsingleton (subH ℚ (s.chartMap ⁻¹' part A E) j) := by rw [e]; exact sub
  have : Subsingleton (subH ℚ (part A E) j) := hl.injective.subsingleton
  have m : range (face E A) = part A E := by
    ext x;constructor
    · rintro ⟨y,rfl⟩;exact y.property.2
    · intro hy; exact ⟨⟨_,x.property,hy⟩,rfl⟩
  exact (subEquiv ℚ _ _ (.inclusion inter_subset_left) m j).symm.injective.subsingleton

end Slice
end AbsoluteHodge.Bridge.Disk.Nearby
