module
public import Bridge.QuotientHost
public import Bridge.QuotientCycle
/-! Purely Betti recognition of ambient classes from a rational algebraic arrow. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} {G : TameFamily F} {W : Hall}


variable {S : Type} [TopologicalSpace S] {g : C(S,G.good)} {l : C(S,W.Pt)}
    {K : Cube (Fin F.n) ⥤ SchFT W.A} (M : G.Frame K) (b : ∀ s, M.g (W.seat (l s)) = g s)
    {t : S} {z : W.Mark} (e : W.loc z = l t)
    {J : Type} [Fintype J] (m : Marking W J (single M.main) F.r)

def host_arrow : M.main ⟶ ambientBase G W where
  hom := (ambientCart G W).pb.lift M.slice.map M.main.π (Subsingleton.elim ..)
  «over» := (ambientCart G W).pb.lift_snd ..

theorem host_image (v : J → ℚ) :
    (∃ w, pullH ℚ (subVal (G.Y (g t))) F.r w = (tame M.slice b).decode m e v) ↔
    ∃ w, pullB (W.seat (W.loc z)) ℚ F.r (singleMap (host_arrow M)) w =
      (m.b z).equivFun.symm v := by
  let x := W.seat (W.loc z)
  let r := M.point ((congrArg (fun z => M.g (W.seat z)) e).trans (b t))
  have d : (Sp.map (algebraMap ℚ W.A)).pt x = ratCx := Subsingleton.elim ..
  let y := (ambientCart G W).an d
  have hy : IsHomeomorph y := ((ambientCart G W).pb.anHomeomorph d).isHomeomorph
  have hr : IsHomeomorph r := M.slice.homeo _
  have sq : y.comp ((host_arrow M).an x) = (subVal (G.Y (g t))).comp r := by
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    change (ambientCart G W).hom.pt ((host_arrow M).hom.pt a.1) = M.slice.map.pt a.1
    rw [← Scheme.pt.pt_comp,show (host_arrow M).hom ≫ (ambientCart G W).hom = M.slice.map
      from (ambientCart G W).pb.lift_fst ..]
  have eq (u : cohom ℚ G.total F.r) :
      pullH ℚ (subVal (G.Y (g t))) F.r u = (tame M.slice b).decode m e v ↔
        pullH ℚ ((host_arrow M).an x) F.r (pullH ℚ y F.r u) =
        singleB x ℚ F.r M.main ((m.b z).equivFun.symm v) := by
    rw [← (pullH_bijective ℚ r hr F.r).injective.eq_iff,← pullH_comp_apply,← sq,
      pullH_comp_apply,point_decode]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨(singleB x ℚ F.r _).symm (pullH ℚ y F.r u), (singleB x ℚ F.r _).injective ?_⟩
    rw [singleB_pullB,LinearEquiv.apply_symm_apply]
    exact (eq u).mp hu
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (pullH_bijective ℚ _ hy F.r).surjective (singleB x ℚ F.r _ w)
    refine ⟨u,(eq u).mpr ?_⟩
    rw [hu,← singleB_pullB,hw]

end AbsoluteHodge.Bridge.Disk.Projection
