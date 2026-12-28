module
public import Bridge.InfinitySlice
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-! The closed part over the divisor is the product of the base
locus with the affine parameter. Pullback on supports is the
restriction to the base locus with the Thom shift. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
set_option maxHeartbeats 1200000

open SFT Limits
variable {K : Type} [Field K] (s : K →+* ℂ) {D B U E V P X Y : SchFT K}
    {a : E ⟶ P} {b : V ⟶ P} {c : D ⟶ X} {d : U ⟶ X}
    (p : ThomPair a b 1) (h : ThomPair c d 1)
    {f : P ⟶ X} {g : E ⟶ D} {q : V ⟶ U}
    (sq : IsPullback a g f c) (com : b ≫ f = q ≫ d)
local notation "σ" => Sp.pt s
include p h sq com

theorem infinity_total (m : ℕ) (op : IsHomeomorph (q.an σ))
    (i : B ⟶ D) (j : Y ⟶ D) [IsAffine Y.X] (cut : PDPair i j m)
    (e : E.pt σ ≃ₜ B.pt σ × ℂ) (he : ∀ x, g.an σ x = i.an σ (e x).1) :
    Surjective (pullH ℚ (f.an σ) ((m:ℤ))) := by
  have := AnRegular.assembled
  have := Purity.assemblyStep
  let r : C(E.pt σ,B.pt σ) := ⟨fun z => (e z).1,e.continuous.fst⟩
  have eq : g.an σ = (i.an σ).comp r := ContinuousMap.ext he
  have rr := pullH_bijective_triv ℚ r e (fun _ => rfl)
  obtain ⟨onto,inj⟩ := infinity_slice s i j m cut
  have hs : Surjective (pullH ℚ (g.an σ) ((m:ℤ)-2)) := by
    rw [eq,pullH_comp,LinearMap.coe_comp]
    exact (rr _).2.comp onto
  have hi : Injective (pullH ℚ (g.an σ) ((m:ℤ)+1-2)) := by
    rw [eq,pullH_comp,LinearMap.coe_comp]
    exact (rr _).1.comp inj
  apply lift_pencil _ _ _ _ (SFT.an_comm σ com) _ (pullH_bijective ℚ _ op _).2
  · intro z
    have w : (m:ℤ)-2+2*(1:ℕ) = m := by omega
    obtain ⟨x,rfl⟩ := (p.thom σ ℚ w).surjective z
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨_,p.relPullH_thom h σ sq com w y⟩
  · intro x y
    have w : (m:ℤ)+1-2+2*(1:ℕ) = m+1 := by omega
    obtain ⟨u,rfl⟩ := (h.thom σ ℚ w).surjective x
    obtain ⟨v,rfl⟩ := (h.thom σ ℚ w).surjective y
    rw [p.relPullH_thom h σ sq com w,p.relPullH_thom h σ sq com w]
    intro hx
    rw [hi ((p.thom σ ℚ w).injective hx)]

#print axioms infinity_total
end AbsoluteHodge.Bridge.Affine.Pencil
