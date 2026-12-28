module
public import Bridge.OrbitRealLayerSlice

/-! A measuring pencil whose zero fiber contains two horizontal
copies of a cycle and an independent transverse test. No equations,
test cycles or choice of pencil are required in the input. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1000000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation WeakLefschetz

variable {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} (α : F.X.X ≅ X.X ⨯ B)
    {d : ℕ} (s t : Sp ℚ ⟶ B)

structure Tests (d : ℕ) where
  σ : Type
  fin : Fintype σ
  A : @Trial F σ fin
  D : @Ambient.Centered F σ fin A
  L : Crossing X d
  first : (L.z.hom ≫ panel α s).rawMap A.g = 0
  other : (L.z.hom ≫ panel α t).rawMap A.g = 0
  last : (L.w.hom ≫ panel α s).rawMap A.g = 0

attribute [instance] Tests.fin

theorem select (wl : Boundary) [IsProper X.π] [PathConnectedSpace (X.pt ratCx)]
    (r : F.r = 2*d) (dim : ∀ x, X.π.rdim x = 2*d)
    {U : F.X.X.IdealSheafData} {T : Fin d → F.X.X.IdealSheafData}
    (sn : F.X.π.SNC (Sum.elim F.D (Option.elim · U T)))
    (c : X.X ⟶ U.subscheme) [IsOpenImmersion c]
    (e : c ≫ U.subschemeι = panel α s)
    [IsAffineHom (panel α s)] (e' : U ≤ (panel α t).ker)
    (agree : ∀ i, (T i).comap (panel α s) = (T i).comap (panel α t))
    (aff : ∀ i, IsAffineOpen ((T i).comap (panel α s)).support.compl) :
    Nonempty (Tests α s t d) := by
  have hd : 0 < d := by have := F.lower;omega
  obtain ⟨σ,fin,A,D,W,h,ha,g,_⟩ := layered _ sn (by
    rw [Fintype.card_option,Fintype.card_fin];omega)
  have hp : U ≤ (panel α s).ker := by
    rw [← e];exact U.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)
  have hx := level_snc h c e
  obtain ⟨L,hz,hw⟩ := crossing wl hd dim hx aff (fun i => by
    rw [support_comap];exact (ha _).preimage _)
  refine ⟨⟨σ,fin,A,D,L,level_zero g _ hp L.z ?_,level_zero g _ e' L.z ?_,
    level_zero g _ hp L.w ?_⟩⟩
  · intro i;left;rw [hz];exact le_iSup (fun j => (T j).comap (panel α s)) i
  · intro i;left;rw [hz,← agree];exact le_iSup (fun j => (T j).comap (panel α s)) i
  · intro i;right;rw [hw];exact le_iSup (fun j => (W (some j)).comap (panel α s)) i

end AbsoluteHodge.Bridge.Disk.Layers
