module
public import Bridge.OrbitRealAnyFiber

/-! Surjectivity from a single transverse member over a possibly
excluded point of the parameter space. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set
open OAI.NumberTheory.Transcendence Betti MumfordTate.M WeakLefschetz

variable {F : Farm} {G : TameFamily F} {I : F.X.X.IdealSheafData}

theorem zero_farm [Purity] [AnRegular] (wl : Boundary)
    (snc : F.X.π.SNC (fun j => Option.elim j I F.D))
    (ha : IsAffineOpen I.support.compl) : ZeroAt ratCx ℚ F.r F.A (I.comap (inc F).hom) := by
  let f : Option (↥F.isB) → Option (Fin F.n) := Option.map Subtype.val
  have hf : Function.Injective f := by
    rintro (_|x) (_|y) h <;> simp [f] at *; exact h
  have : IsProper F.X.π := IsProjective.isProper _
  refine wl (algebraMap ℚ ℂ) (snc.restrict hf) none ha
    (F.r+1) F.dim (inc F) ?_ _ (by omega)
  intro x
  rw [inc,openImm_hom,Scheme.Opens.range_ι]
  refine (F.memU x).trans ?_
  refine ⟨fun h => ?_,fun h j hj => h (some ⟨j,hj⟩) (by simp)⟩
  rintro (_|y) hy
  · exact (hy rfl).elim
  · exact h _ y.property

theorem onto_any [Purity] [AnRegular] (wl : Boundary)
    (snc : F.X.π.SNC (fun j => Option.elim j I F.D))
    (ha : IsAffineOpen I.support.compl)
    (f : C((F.X.closedSub I).pt ratCx,G.total))
    (eq : (G.p.an ratCx).comp f = (F.X.closedImm I).an ratCx)
    (a : G.P) (fiber : range f = G.f ⁻¹' {a}) :
    Function.Surjective (pullH ℚ (G.p.an ratCx) F.r) := by
  have hi := injects_farm wl snc ha
  let i := inc F
  let v := i.closedSub _ I le_rfl
  let j := F.A.closedImm (I.comap i.hom)
  have sq : (G.p.an ratCx).comp (f.comp (v.an ratCx)) =
      (i.an ratCx).comp (j.an ratCx) := by
    rw [← ContinuousMap.comp_assoc,eq]
    exact an_comm ratCx (i.closedSub_imm _ I le_rfl)
  intro x
  have hx : δH ℚ ((F.X.closedImm I).an ratCx) F.up (pullH ℚ f F.r x) = 0 := by
    have h := restrict G _ _ sq F.r x
    rw [pullH_comp_apply] at h
    apply (show Function.Injective (relPullH ℚ _ _ _ _
      (an_comm ratCx (i.closedSub_imm _ I le_rfl).symm) F.d) from by
        rw [← F.up]; exact hi)
    rw [map_zero,relPullH_δH,h,δH_pullH]
  obtain ⟨w,hw⟩ := (exact_pullH_δH ℚ _ F.up _).mp hx
  refine ⟨w, cuts_injective f eq a fiber (zero_farm wl snc ha) ?_⟩
  rw [← pullH_comp_apply,eq]
  exact hw

end AbsoluteHodge.Bridge.Disk.Ambient
