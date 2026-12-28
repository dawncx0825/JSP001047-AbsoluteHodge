module
public import Bridge.OrbitRealCross

/-! Two horizontal copies have identical restrictions of every ambient
class. The connecting path lives in the projective product, so it may
meet singular members or cross the divisor at infinity. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory Limits SFT Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
open scoped unitInterval

variable {F : Farm} {G : TameFamily F} {T B : Scheme.{0}}
    {X Y Z : SFT T} (A : G.Slice Y) (d : Y ⟶ X)
    (h : Y.X ⟶ B) (merge : X.X ⨯ B ⟶ F.X.X)
    (eq : A.p = prod.lift d.hom h ≫ merge)
    {i j : Z ⟶ Y}
    {s t : T ⟶ B} (hi : i.hom ≫ h = Z.π ≫ s)
    (hj : j.hom ≫ h = Z.π ≫ t)
    (idj : i ≫ d = j ≫ d) {r : T.pt ℂ}

include eq hi in
theorem point_level (z : Z.pt r) :
    merge.pt ((Scheme.pt.prodHomeomorph X.X B).symm
      ((i ≫ d).hom.pt z.val, s.pt r)) =
      G.p.hom.pt (A.map.pt (i.hom.pt z.val)) := by
  rw [← Scheme.pt.pt_comp]
  change _ = A.p.pt _
  rw [eq,Scheme.pt.pt_comp]
  apply congrArg (Scheme.Hom.pt merge)
  apply (Scheme.pt.prodHomeomorph X.X B).injective
  rw [Homeomorph.apply_symm_apply]
  change (_,_) = (Scheme.Hom.pt prod.fst _,Scheme.Hom.pt prod.snd _)
  rw [← Scheme.pt.pt_comp _ prod.fst,← Scheme.pt.pt_comp _ prod.snd,prod.lift_fst,prod.lift_snd,
    ← Scheme.pt.pt_comp i.hom h,hi,Scheme.pt.pt_comp,z.property]
  exact Prod.ext (Scheme.pt.pt_comp ..) rfl

include eq hi hj idj in
theorem equal_levels {f g : C(Z.pt r,G.total)}
    (fi : ∀ z, (f z).val = A.map.pt (i.hom.pt z.val))
    (gj : ∀ z, (g z).val = A.map.pt (j.hom.pt z.val))
    (path : Joined (s.pt r) (t.pt r))
    (surj : Function.Surjective (pullH ℚ (G.p.an ratCx) F.r))
    (w : cohom ℚ G.total F.r) : pullH ℚ f F.r w = pullH ℚ g F.r w := by
  obtain ⟨x,rfl⟩ := surj w
  obtain ⟨p⟩ := path
  let u : C(I × Z.pt r,F.X.pt ratCx) :=
    ⟨fun a => ⟨merge.pt ((Scheme.pt.prodHomeomorph X.X B).symm
      ((i ≫ d).hom.pt a.2.val,p a.1)),Subsingleton.elim ..⟩,
      (merge.continuous_pt.comp ((Scheme.pt.prodHomeomorph X.X B).symm.continuous.comp
        (((i ≫ d).hom.continuous_pt.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (p.continuous.comp continuous_fst)))).subtype_mk _⟩
  rw [← pullH_comp_apply,← pullH_comp_apply]
  have e : ((G.p.an ratCx).comp f).Homotopic ((G.p.an ratCx).comp g) := by
    refine ⟨u,fun z => Subtype.ext ?_,fun z => Subtype.ext ?_⟩
    · change merge.pt ((Scheme.pt.prodHomeomorph X.X B).symm (_,p 0)) =
        G.p.hom.pt (f z).val
      rw [fi,p.source]
      exact point_level A d h merge eq hi z
    · change merge.pt ((Scheme.pt.prodHomeomorph X.X B).symm
        ((i ≫ d).hom.pt z.val,p 1)) = G.p.hom.pt (g z).val
      rw [gj,p.target,idj]
      exact point_level A d h merge eq hj z
  rw [pullH_eq_of_homotopic ℚ e]

end AbsoluteHodge.Bridge.Disk.Ambient
