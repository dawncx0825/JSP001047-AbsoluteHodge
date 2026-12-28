module
public import Bridge.OrbitRealNeighborhoodMap

/-! Choose one tubular neighborhood on which all middle-degree classes
extend linearly, and every ambient class is extended by restriction. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Topology Set
variable {X : Type} [TopologicalSpace X] {D : Set X} {i : ℤ}

structure Extension (D : Set X) (i : ℤ) where
  U : Set X
  op : IsOpen U
  sub : D ⊆ U
  map : cohom ℚ D i →ₗ[ℚ] cohom ℚ U i
  back (x) : pullH ℚ (subIncl sub) i (map x) = x
  amb (w) : map (pullH ℚ (subVal D) i w) = pullH ℚ (subVal U) i w

theorem extension [Tautness] (hx : BettiRegular X) (hd : BettiRegular D)
    (fx : MVFinite X) (fd : MVFinite D) (i : ℤ) : Nonempty (Extension D i) := by
  have := MVFinite.finite ℚ ℚ fx i
  have := MVFinite.finite ℚ ℚ fd i
  obtain ⟨U,op,h,g,back⟩ := extend_all hx hd (LinearMap.id (M := cohom ℚ D i))
  let f := g ∘ₗ pullH ℚ (subVal D) i - pullH ℚ (subVal U) i
  have hz (w) : pullH ℚ (subIncl h) i (f w) = 0 := by
    simp only [f,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,back,LinearMap.id_apply,
      ← pullH_comp_apply,subVal_subIncl,sub_self]
  have ha : IsEmbedding (subIncl h) := IsEmbedding.of_comp_iff
    (g := Subtype.val) .subtypeVal |>.mp (.subtypeVal)
  obtain ⟨W,ow,r,eq⟩ := shrink_all (hx.isOpen op) hd ha f hz
  let V : Set X := Subtype.val '' W
  have e : IsOpen V := op.isOpenEmbedding_subtypeVal.isOpenMap _ ow
  have k : D ⊆ V := fun x hx => ⟨⟨x,h hx⟩,r ⟨⟨x,hx⟩,rfl⟩,rfl⟩
  have l : V ⊆ U := by rintro x ⟨y,_,rfl⟩;exact y.property
  refine ⟨⟨V,e,k,pullH ℚ (subIncl l) i ∘ₗ g,fun x => ?_,fun w => ?_⟩⟩
  · rw [LinearMap.comp_apply,← pullH_comp_apply]
    exact back x
  · have mem (x : V) : subIncl l x ∈ W := by
      obtain ⟨y,hy,hxy⟩ := x.property
      exact (show y = subIncl l x from Subtype.ext hxy) ▸ hy
    let b : C(V,W) := ⟨fun x => ⟨_,mem x⟩,(subIncl l).continuous.subtype_mk _⟩
    have he : pullH ℚ (subIncl l) i (f w) = 0 := by
      change pullH ℚ ((subVal W).comp b) i (f w) = 0
      rw [pullH_comp_apply,eq,map_zero]
    simp only [f,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,sub_eq_zero,
      ← pullH_comp_apply,subVal_subIncl] at he
    exact he

end AbsoluteHodge.Bridge.Disk.Nearby
