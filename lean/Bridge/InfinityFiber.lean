module
public import Bridge.InfinityTotal

/-! The ambient cohomology computation works directly on an affine
line inside the incidence space. No topological condition is placed
on the other parallel lines, in particular the one through zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
set_option maxHeartbeats 1200000

open MumfordTate.M.Pencil Topology
variable {T L : Type} [TopologicalSpace T] [TopologicalSpace L]
    {G : VanPacket T (L × ℂ)} {v : L}

theorem fiber_from_total {A R : Type} [TopologicalSpace A] [TopologicalSpace R]
    (p : C(T,A)) (e : C(R,T)) (em : IsEmbedding e)
    (im : range e = G.Z v univ)
    (n : ℕ) (cof : ((line v ⁻¹' G.good)ᶜ).Finite)
    (sur : Surjective (pullH ℚ (p.comp e) n)) : OneFiber G v ((n:ℤ)+1) := by
  obtain ⟨t,ht⟩ := cof.exists_notMem
  let u : G.good := ⟨line v t,not_not.mp ht⟩
  have hu : G.Over v univ u := ⟨rfl,mem_univ _⟩
  refine ⟨u,hu,?_⟩
  rw [add_sub_cancel_right]
  let g := subRep e _ im
  have h : IsHomeomorph g := isHomeomorph_subRep e _ em im
  have onto : Surjective (pullH ℚ (subVal (G.Z v univ)) n) := by
    intro x
    obtain ⟨a,ha⟩ := sur (pullH ℚ g n x)
    refine ⟨pullH ℚ p n a,(pullH_bijective ℚ _ h n).1 ?_⟩
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact ha
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨y,by rw [← pullH_comp_apply];rfl⟩

open SFT Limits
variable {K : Type} [Field K] (s : K →+* ℂ) {D B U E V P X Y : SchFT K}
    {a : E ⟶ P} {b : V ⟶ P} {c : D ⟶ X} {d : U ⟶ X}
    (p : ThomPair a b 1) (h : ThomPair c d 1)
    {f : P ⟶ X} {g : E ⟶ D} {q : V ⟶ U}
    (sq : IsPullback a g f c) (com : b ≫ f = q ≫ d)
local notation "σ" => Sp.pt s
include p h sq com

theorem infinity_fiber (m : ℕ) (op : IsHomeomorph (q.an σ))
    (i : B ⟶ D) (j : Y ⟶ D) [IsAffine Y.X] (cut : PDPair i j m)
    (e : E.pt σ ≃ₜ B.pt σ × ℂ) (he : ∀ x, g.an σ x = i.an σ (e x).1)
    (proj : C(T,X.pt σ)) (r : C(P.pt σ,T)) (em : IsEmbedding r)
    (im : range r = G.Z v univ) (hr : proj.comp r = f.an σ)
    (cof : ((line v ⁻¹' G.good)ᶜ).Finite) : OneFiber G v ((m:ℤ)+1) :=
  fiber_from_total proj r em im m cof
    (by rw [hr]; exact infinity_total s p h sq com m op i j cut e he)

#print axioms fiber_from_total
#print axioms infinity_fiber
end AbsoluteHodge.Bridge.Affine.Pencil
