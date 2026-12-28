module
public import Bridge.OpenLift
public import Bridge.OpenCube

/-! The filtered and ordinary complexes used by the comparison
both have extensions with the required vanishing properties. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 2200000

theorem lift_inj (p : ℤ) (A : PlotCat.{0} .hol) (q : ℤ) :
    Function.Injective (((smoothLift p).app (op A)).f q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (Form.toGlobalFil_bijective A p q).surjective x
  obtain ⟨b,rfl⟩ := (Form.toGlobalFil_bijective A p q).surjective y
  change (Form.ofGlobal A).f q ((Form.toGlobal A).f q a.val) =
    (Form.ofGlobal A).f q ((Form.toGlobal A).f q b.val) at h
  rw [Form.ofGlobal_toGlobal_apply,Form.ofGlobal_toGlobal_apply] at h
  exact congrArg _ (Subtype.ext h)

theorem lift_surj (p : ℤ) (A : PlotCat.{0} .hol) (q : ℤ) (x : (Form.cx A).E q)
    (hx : (Form.val x).IsFil p) :
    ∃ a, ((smoothLift p).app (op A)).f q a = x := by
  refine ⟨(Form.toGlobalFil A p).f q ⟨x,hx⟩,?_⟩
  change (Form.ofGlobal A).f q ((Form.toGlobal A).f q x) = x
  exact Form.ofGlobal_toGlobal_apply ..

variable {K : Type} [Field K] {ι : Type} [LinearOrder ι]
    {X : Cube ι ⥤ SchFT K} {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π) (s : K →+* ℂ)
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)
local notation "Q" => formsVia AF

theorem read_res (a : Cube ι) (i : ι) (q) (u : E X (Q) a q) :
    Form.val (res X (Q) a i q u) = along X (Sp.pt s) a i (Form.val u) := rfl

include h hs hp
theorem lift_diagram (P : (SchFT K)ᵒᵖ ⥤ Cx.{0}) (τ : Cx.NatX P (Q)) (p : ℤ)
    (inj : ∀ (A : SchFT K) q, Function.Injective ((τ.app (op A)).f q))
    (fil : ∀ (A : SchFT K) q x, (Form.val ((τ.app (op A)).f q x)).IsFil p)
    (surj : ∀ (A : SchFT K) q (x : (Form.cx (A.pt (Sp.pt s))).E q),
      (Form.val x).IsFil p → ∃ a, (τ.app (op A)).f q a = x) :
    CanLift X P := by
  intro a i _ q u J _ zero
  let e := fun b => (τ.app (op (X.obj b))).f q
  have nat (b j) (v : E X P b q) :
      along X (Sp.pt s) b j (Form.val (e b v)) = Form.val (e (more b j) (res X P b j q v)) := by
    rw [← read_res]
    exact congrArg Form.val (τ.naturality_apply (X.map (step b j)).op v)
  obtain ⟨α,da,fa,ea,za⟩ := lift_forms h hs hp (Sp.pt s) a i (Form.val (e _ u))
    (Form.hasDeg_val _) (fil _ q u) J (by
      intro j hj hja
      rw [nat,zero j hj hja,map_zero,map_zero])
  obtain ⟨v,hv⟩ := surj (X.obj a) q (Form.term q α) (by rw [da.val_term];exact fa)
  have ev : Form.val (e a v) = α := (congrArg Form.val hv).trans da.val_term
  refine ⟨v,inj _ q (Form.val_injective ?_),fun j hj hja => inj _ q (Form.val_injective ?_)⟩
  · rw [← ev,nat] at ea
    exact ea
  · have z := za j hj hja
    rw [← ev,nat] at z
    rw [map_zero,map_zero]
    exact z

theorem lift_ordinary : CanLift X (Q) :=
  lift_diagram h hs hp s (Q) (Cx.NatX.id _) 0
    (fun _ _ => Function.injective_id) (fun _ _ _ => Form.isFil_nonpos le_rfl _)
    (fun _ _ x _ => ⟨x,rfl⟩)

theorem lift_filtered (p : ℤ) : CanLift X ((AF).op ⋙ (filteredDiagram p).cx.globalCx) :=
  lift_diagram h hs hp s _ ((smoothLift p).whisker (AF).op) p
    (fun A => lift_inj p ((AF).obj A)) (fun A => smoothLift_filtered p ((AF).obj A))
    (fun A => lift_surj p ((AF).obj A))

#print axioms lift_ordinary
#print axioms lift_filtered
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
