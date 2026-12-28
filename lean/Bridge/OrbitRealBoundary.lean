module
public import Bridge.OrbitRealStation

/-! Identify the supported part of the ordinary cohomology using the
algebraic boundary map in the given Betti marking. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies

variable {W : Hall} {S : Type} [TopologicalSpace S]
    {F : Farm} {G : TameFamily F} {g : C(S,G.good)}
    {l : C(S,W.Pt)} {K : Cube (Fin F.n) ⥤ SchFT W.A}
    (M : G.Frame K) (b : ∀ s, M.g (W.seat (l s)) = g s)
    {t : S}

theorem point_read {x : W.Pt} (e : x = l t) {n : ℤ}
    (u : (single M.main).HB (W.seat x) ℚ n) :
    pullH ℚ (M.point ((congrArg (fun z => M.g (W.seat z)) e).trans (b t))) n
      ((tame M.slice b).read t e u) = singleB (W.seat x) ℚ n _ u := by
  subst x
  have eq : ((tame M.slice b).atPoint t).comp (M.point (b t)) = .id _ :=
    ContinuousMap.ext fun z => (inverse M.slice b t).apply_symm_apply z
  unfold read
  rw [← pullH_comp_apply,eq,pullH_id]
  rfl

variable {J : Type} [Fintype J] {x : W.Mark} (e : W.loc x = l t)
    (m : Marking W J (single M.main) F.r)

theorem point_decode (u : J → ℚ) :
    pullH ℚ (M.point ((congrArg (fun z => M.g (W.seat z)) e).trans (b t))) F.r
      ((tame M.slice b).decode m e u) =
      singleB (W.seat (W.loc x)) ℚ F.r _ ((m.b x).equivFun.symm u) := by
  rw [Module.Basis.equivFun_symm_apply, ← point_read M b e]
  exact congrArg (pullH ℚ (M.point ((congrArg (fun z => M.g (W.seat z)) e).trans (b t))) F.r)    ((tame M.slice b).linear e (m.b x) u).symm

theorem nonambient [AnRegular] [Poincare] [HBFinite]
    (hr : RichRestriction) (hv : F.Vanish)
    (u : J → ℚ)
    (res : pullB (W.seat (W.loc x)) ℚ F.r (singleMap M.j) ((m.b x).equivFun.symm u) = 0)
    (w : cohom ℚ G.total F.r)
    (hu : (tame M.slice b).decode m e u = pullH ℚ (subVal (G.Y (g t))) F.r w) :
    u = 0 := by
  apply ((tame M.slice b).decode_bijective (tame_homeo _ _ t) m e).injective
  rw [map_zero]
  apply outside M ((congrArg (fun z => M.g (W.seat z)) e).trans (b t)) hr hv _ _ w hu
  rw [point_decode,← singleB_pullB,res,map_zero]

end AbsoluteHodge.Bridge.Disk.Projection
