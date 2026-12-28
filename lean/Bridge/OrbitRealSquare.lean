module
public import Bridge.OrbitRealDeletionSNC
public import Bridge.OrbitRealAlgebraic

/-! Restriction of an ambient class to an open in the base of the
incidence family. The class on the smaller open is computed via the
affine projection. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {F : Farm} (G : TameFamily F)

abbrev inc (F : Farm) := F.X.openImm F.U

theorem lift {D : Type} [TopologicalSpace D]
    (f : C(D,G.total)) (u : C(D,F.A.pt ratCx))
    (sq : (G.p.an ratCx).comp f = ((inc F).an ratCx).comp u) :
    ∃ v : C(D,G.part F.U), (G.locIn F.U).comp v = f ∧
      (G.locOut F.U).comp v = u := by
  have h (x : D) : f x ∈ G.locus F.U := by
    rw [G.mem_locus]
    change ((G.p.an ratCx) (f x)).val.support ∈ F.U
    rw [show G.p.an ratCx (f x) = (inc F).an ratCx (u x) from DFunLike.congr_fun sq x]
    exact (u x).val.support.property
  let v : C(D,G.part F.U) := ⟨fun x => (G.partLocus F.U).symm ⟨f x,h x⟩,
    (G.partLocus F.U).symm.continuous.comp (f.continuous.subtype_mk h)⟩
  have eq : (G.locIn F.U).comp v = f := ContinuousMap.ext fun x =>
    congrArg Subtype.val ((G.partLocus F.U).apply_symm_apply ⟨f x,h x⟩)
  refine ⟨v,eq,ContinuousMap.ext fun x => ((inc F).isOpenEmbedding_an ratCx).injective ?_⟩
  have w : ((inc F).an ratCx).comp ((G.locOut F.U).comp v) =
      ((inc F).an ratCx).comp u := by
    rw [← ContinuousMap.comp_assoc,← sq, ← eq,← ContinuousMap.comp_assoc]
    exact congrArg (fun a => ContinuousMap.comp a v)
      (an_comm ratCx (G.p.openSub_imm _ F.U le_rfl))
  exact DFunLike.congr_fun w x

theorem restrict {D : Type} [TopologicalSpace D]
    (f : C(D,G.total)) (u : C(D,F.A.pt ratCx))
    (sq : (G.p.an ratCx).comp f = ((inc F).an ratCx).comp u)
    (n : ℤ) (x : cohom ℚ G.total n) :
    pullH ℚ f n x = pullH ℚ u n (G.ontoAffine ℚ n x) := by
  obtain ⟨v,rfl,rfl⟩ := lift G f u sq
  rw [pullH_comp_apply,pullH_comp_apply,G.pull_ontoAffine]

end AbsoluteHodge.Bridge.Disk.Ambient
