module
public import Bridge.OrbitRealHorizontal
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense

/-! Construction of the horizontal tests on a rational product Farm
with an SNC boundary split into vertical and horizontal factors. -/
@[expose] public noncomputable section
set_option maxHeartbeats 950000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz

variable {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} (α : F.X.X ≅ X.X ⨯ B)
    (s t : Sp ℚ ⟶ B) {ι κ : Type} {D : ι → X.X.IdealSheafData}
    {H : κ → F.X.X.IdealSheafData} {U : F.X.X.IdealSheafData}

def project : F.X.X ⟶ X.X := α.hom ≫ prod.fst

theorem retract : panel α s ≫ project α = 𝟙 _ := by simp [panel,project]

theorem panel_closed : IsClosedImmersion (panel α s) := by
  have := IsProjective.isProper F.X.π
  have : IsSeparated (project α) :=
    @IsSeparated.of_comp _ _ _ _ X.π (by rw [Subsingleton.elim (project α ≫ X.π) F.X.π];infer_instance)
  have : IsClosedImmersion (panel α s ≫ project α) := by rw [retract];infer_instance
  exact IsClosedImmersion.of_comp _ (project α)

include α s in
theorem down_connected : PathConnectedSpace (X.pt ratCx) := by
  have : PathConnectedSpace (F.X.pt ratCx) := by
    refine pathConnectedSpace_pt_of_snc F.snc (F.X.openImm F.U) ?_ ratCx
    intro x h
    rw [openImm_hom,Scheme.Opens.range_ι]
    exact (F.memU x).mpr fun i _ => h i
  let p : F.X ⟶ X := ⟨project α,Subsingleton.elim ..⟩
  have surj : Function.Surjective (p.an ratCx) := by
    intro x
    refine ⟨⟨(panel α s).pt x.val,Subsingleton.elim ..⟩,Subtype.ext ?_⟩
    change (project α).pt ((panel α s).pt x.val) = x.val
    rw [← Scheme.pt.pt_comp,retract,Scheme.pt.pt_id]
  exact surj.pathConnectedSpace (p.an ratCx).continuous

theorem prepare {d : ℕ} (r : F.r = 2*d) (wl : Boundary)
    (hx : X.π.SNC D) (sn : (project α).SNC H)
    {e : Fin F.n ⊕ Unit → ι ⊕ κ} (he : Function.Injective e)
    (link : ∀ i, Sum.elim F.D (fun _ : Unit => U) i =
      Sum.elim (fun i => (D i).comap (project α)) H (e i))
    (c : X.X ⟶ U.subscheme) [IsOpenImmersion c]
    (eq : c ≫ U.subschemeι = panel α s) (other : U ≤ (panel α t).ker) :
    Nonempty (Tests α s t d) := by
  have cl := panel_closed α s
  have : IsProjective X.π := by
    rw [Subsingleton.elim X.π (panel α s ≫ F.X.π)]
    exact IsProjective.comp_isClosedImmersion ..
  have := IsProjective.isProper X.π
  have := down_connected α s
  obtain ⟨T,hT,ha⟩ := downstairs hx d
  have full := upstairs sn he link hT
  have su : F.X.π.SNC (fun _ : Unit => U) :=
    full.restrict (e := fun _ => .inr none) (Function.injective_of_subsingleton _)
  have : Smooth (F.X.closedSub U).π := (snc_closedSub su ()).smooth
  have dim (x : X.X) : X.π.rdim x = 2*d := by
    have hi := pureDim_closedSub su () (d := F.r+1) F.dim (c x)
    rw [Subsingleton.elim X.π (c ≫ (F.X.closedSub U).π),Scheme.Hom.rdim_comp,
      Scheme.Hom.rdim_of_etale,zero_add,hi]
    omega
  refine select α s t wl r dim full c eq other ?_ ?_
  · intro i
    rw [← comap_comp,← comap_comp,retract,retract]
  · intro i
    rw [← comap_comp,retract,comap_id]
    exact ha i

end AbsoluteHodge.Bridge.Disk.Layers
