module
public import Bridge.PathProbe
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI

/-! It suffices to start from relative classes supported away from an
open neighborhood of the boundary in the probe. The probe itself need
not be Betti-regular. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section
variable {X D U Y E V : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace U] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace V]
    [SupportProducts] {i k l : ℤ}

theorem eval_cup {b : C(D,X)} {j : C(U,X)} (p : SupportPair b j)
    {c : C(E,Y)} {j' : C(V,Y)} {S : Set Y} (d : range c ⊆ S) (hs : NearSupp S j')
    (f : C(X,Y)) (r : C(D,E)) (e : f.comp b = c.comp r)
    (t : C(U,V)) (sq : f.comp j = j'.comp t) (h : i+k=l)
    (x : cohom ℚ V i) (y : subH ℚ S k) :
    relPullH ℚ b c f r e l (fromSub ℚ c d l (hs.cup h x y)) =
      supportCup b j h (pullH ℚ t i x)
        (relPullH ℚ b c f r e k (fromSub ℚ c d k y)) := by
  have g : range b ⊆ f ⁻¹' S := by
    rintro _ ⟨z,rfl⟩
    exact d ⟨r z,(DFunLike.congr_fun e z).symm⟩
  have hw := p.near g (hs.isOpen.preimage f.continuous)
  rw [relPullH_fromSub _ g _ _ _ _ _ (mapsTo_preimage f S),
    relPullH_fromSub _ g _ _ _ _ _ (mapsTo_preimage f S),
    p.supportCup_fromSub _ g hw, hs.subPull_cup hw f _ t sq.symm]

end

variable {A : Type} [CommRing A] (p : C(↑unitInterval,(Sp A).pt ℂ)) (F : Fiber A)

theorem near_bdry {S : Set (track p F.X)} (h : range (run p F.bdryAlg) ⊆ S)
    (op : IsOpen S) : NearSupp S (run p F.M.j) := by
  refine ⟨op,run_open p _,?_⟩
  rw [run_range] at h ⊢
  intro x hx
  change x.val.1 ∈ range F.M.j.hom.pt
  rw [Scheme.Hom.range_pt_support]
  by_contra hn
  apply hx
  apply h
  change x.val.1 ∈ range F.bdryAlg.hom.pt
  rw [Scheme.Hom.range_pt_support,Fiber.bdryAlg,SFT.closedImm_hom,
    Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hn

theorem one_dim {E : Type} [AddCommGroup E] [Module ℚ E] (f g : E →ₗ[ℚ] ℚ)
    (hf : Function.Bijective f) (hg : ∃ x, g x = 1) :
    Function.Bijective g ∧ ∃ c : ℚ, c ≠ 0 ∧ ∀ y, g y = c * f y := by
  obtain ⟨a,ha⟩ := hf.surjective 1
  have h (y) : g y = g a * f y := by
    have e : f y • a = y := hf.injective (by rw [map_smul,ha,smul_eq_mul,mul_one])
    exact (congrArg g e).symm.trans (by rw [map_smul,smul_eq_mul,mul_comm])
  obtain ⟨b,hb⟩ := hg
  have n : g a ≠ 0 := by
    intro hz
    rw [h,hz,zero_mul] at hb
    exact zero_ne_one hb
  refine ⟨⟨fun x y e => hf.injective (mul_left_cancel₀ n ?_),fun y => ⟨y • b,?_⟩⟩,_,n,h⟩
  · rw [← h,← h,e]
  · rw [map_smul,hb,smul_eq_mul,mul_one]

#print axioms eval_cup
#print axioms near_bdry
#print axioms one_dim
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
