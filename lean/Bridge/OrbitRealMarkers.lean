module
public import Bridge.OrbitRealCylinder

/-! The absolute rational markers on the projective line are disjoint
and lie in the same path component. -/
@[expose] public noncomputable section
set_option maxHeartbeats 330000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT
open OAI.NumberTheory.Transcendence MumfordTate.M

abbrev a₁ : Sp ℚ ⟶ PSpace (Fin 2) := oneS (Sp ℚ) ≫ prod.snd
abbrev a₂ : Sp ℚ ⟶ PSpace (Fin 2) := twoS (Sp ℚ) ≫ prod.snd

theorem apart : Disjoint (range a₂) (range a₁) := by
  let p : ProjectiveLine (Sp ℚ) ⟶ PSpace (Fin 2) := prod.snd
  have : Mono p := ⟨fun _ _ h => ProjectiveLine.hom_ext (Subsingleton.elim ..) h⟩
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have e : oneS (Sp ℚ) y = twoS (Sp ℚ) x := p.injective hy
  exact disjoint_left.mp (sep (Sp ℚ)) ⟨y,e⟩ ⟨x,rfl⟩

theorem gm_path : PathConnectedSpace ((Gm ℚ).pt ratCx) :=
  (Gm.anHomeomorph ratCx).symm.surjective.pathConnectedSpace (Homeomorph.continuous _)

theorem joined : Joined (a₁.pt ratCx) (a₂.pt ratCx) := by
  let p : ProjectiveLine (Sp ℚ) ⟶ PSpace (Fin 2) := prod.snd
  have h : IsUnit ((1 : Γ(Sp ℚ,⊤))+1) := by
    simpa using (isUnit_iff_ne_zero.mpr (by norm_num : (1:ℚ) + 1 ≠ 0)).map
      (Sp.global.toRingHom (R := ℚ))
  let z (u : Γ(Sp ℚ,⊤)ˣ) : (Gm ℚ).pt ratCx :=
    ⟨(Gm.lift (𝟙 _) u).pt ratCx,by rw [← Scheme.pt.pt_comp,Gm.lift_π,Scheme.pt.pt_id]⟩
  let m (x : (Gm ℚ).pt ratCx) := (Gm.j ℚ ≫ p).pt x.val
  have e (u) : m (z u) = (ProjectiveLine.mk 0 (𝟙 _) u.val ≫ p).pt ratCx := by
    change (Gm.j ℚ ≫ p).pt ((Gm.lift (𝟙 _) u).pt ratCx) = _
    rw [← Scheme.pt.pt_comp,← Category.assoc,Gm.lift_j]
  have := gm_path
  have a : Joined (m (z 1)) (m (z h.unit)) := by
    exact ⟨(PathConnectedSpace.somePath _ _).map
      ((Gm.j ℚ ≫ p).continuous_pt.comp continuous_subtype_val)⟩
  rw [e,e] at a
  exact a

theorem oneS_eq (X : SchFT ℚ) :
    prod.lift (𝟙 X.X) (X.π ≫ a₁) = oneS X.X := by
  apply ProjectiveLine.hom_ext
  · rw [oneS,mk_π,ProjectiveLine.π,prod.lift_fst]
  · rw [prod.lift_snd,a₁,← Category.assoc,oneS,comp_mk,map_one,
      ← map_snd X.π,← Category.assoc (oneS X.X)]
    simp [oneS,mk_map]

theorem twoS_eq (X : SchFT ℚ) :
    prod.lift (𝟙 X.X) (X.π ≫ a₂) = twoS X.X := by
  apply ProjectiveLine.hom_ext
  · rw [twoS,mk_π,ProjectiveLine.π,prod.lift_fst]
  · rw [prod.lift_snd,a₂,← Category.assoc,twoS,comp_mk,map_add,map_one,
      ← map_snd X.π,← Category.assoc (twoS X.X)]
    simp [twoS,mk_map]

end AbsoluteHodge.Bridge.Disk.Layers
