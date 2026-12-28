module
public import Bridge.OrbitRealSquare

/-! The incidence projection is surjective on middle cohomology.
The open part is trivial, and injectivity on relative cohomology
extends the resulting restriction across the divisor at infinity. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set
open OAI.NumberTheory.Transcendence Betti MumfordTate.M WeakLefschetz

variable {F : Farm} {G : TameFamily F} {I : F.X.X.IdealSheafData}

theorem injects_farm [Purity] [AnRegular] (wl : Boundary)
    (snc : F.X.π.SNC (fun j => Option.elim j I F.D))
    (ha : IsAffineOpen I.support.compl) : Injects ratCx F.r I (inc F) := by
  let f : Option (↥F.isB) → Option (Fin F.n) := Option.map Subtype.val
  have hf : Function.Injective f := by
    rintro (_|x) (_|y) h <;> simp [f] at *; exact h
  have : IsProper F.X.π := IsProjective.isProper _
  refine injects_boundary wl (algebraMap ℚ ℂ) (snc.restrict hf) none ha
    (F.r+1) F.dim (inc F) ?_ _ (by omega)
  intro x
  rw [inc,openImm_hom,Scheme.Opens.range_ι]
  refine (F.memU x).trans ?_
  refine ⟨fun h => ?_,fun h j hj => h (some ⟨j,hj⟩) (by simp)⟩
  rintro (_|y) hy
  · exact (hy rfl).elim
  · exact h _ y.property

theorem middle_inj (a : G.good) :
    Function.Injective (pullH ℚ (subVal (G.Y a)) F.r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ F.r x).mp hx
  rw [(G.sharpPencil.concentrated (n := F.r) (by unfold Farm.d; omega) a).elim y 0,
    map_zero]

theorem onto_of_injects (hi : Injects ratCx F.r I (inc F))
    (a : G.good)
    (φ : C((F.X.closedSub I).pt ratCx,G.Y a)) (homeo : IsHomeomorph φ)
    (eq : (G.p.an ratCx).comp ((subVal (G.Y a)).comp φ) = (F.X.closedImm I).an ratCx) :
    Function.Surjective (pullH ℚ (G.p.an ratCx) F.r) := by
  let f := (subVal (G.Y a)).comp φ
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
  refine ⟨w,middle_inj a ((pullH_bijective ℚ _ homeo F.r).1 ?_)⟩
  rw [← pullH_comp_apply,← pullH_comp_apply,← pullH_comp_apply,eq]
  exact hw

end AbsoluteHodge.Bridge.Disk.Ambient
