module
public import Bridge.ChartValue
public import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

variable [Connectivity] {d : Option ι → X.X.Raw} (S : System X L d)
    (r : K →+* ℂ) [Smooth X.π] [ConnectedSpace (X.pt (Sp.pt r))]
    {m : ℕ} (dim : ∀ x, X.π.rdim x = m)
set_option maxHeartbeats 1800000

omit [Connectivity] in
theorem complex_connected (r : K →+* ℂ) (X : SchFT K) [Connectivity]
    [ConnectedSpace (X.pt (Sp.pt r))] : ConnectedSpace (X.baseChange (Sp.map r)).X := by
  have q : (Sp.map r).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt r := by rw [Sp.map_pt,Sp.toRingHom_pt];rfl
  let e := (X.cart (Sp.map r)).pb.anHomeomorph q
  exact (Connectivity.conn_iff _ _).mp (e.symm.surjective.connectedSpace e.symm.continuous)

variable [IsNoetherianRing K]
include S dim in
theorem domain :
    ∃ (Z : SchFT ℂ) (b : Z.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z)))
      (j : Z.ratPt → X.pt (Sp.pt r)), Smooth Z.π ∧ PreirreducibleSpace Z.X ∧
      (∀ z, Z.π.rdim z = m) ∧ Z.Renders (perturb S b hb).h ∧
      IsOpenEmbedding j ∧ (∀ x, (j x).val = b.pt x.val) ∧
      (∀ p, p ∈ range j ↔ p.val.eval (d none) ≠ 0) ∧
      ∃ i : Z ⟶ X.baseChange (Sp.map r), IsOpenImmersion i.hom ∧ b = i.hom ≫ (X.cart (Sp.map r)).hom := by
  let U := X.X.unitOpen (d none)
  let D := X.baseChange (Sp.map r)
  let c := X.cart (Sp.map r)
  let Z := D.openSub (c.hom ⁻¹ᵁ U)
  let i : Z ⟶ D := D.openImm _
  let b := i.hom ≫ c.hom
  have hb : ∀ z, IsUnit (d none (b z)) := fun z => Scheme.isUnit_of_mem_unitOpen z.property
  have sm : Smooth D.π := MorphismProperty.of_isPullback c.pb inferInstance
  have co : ConnectedSpace D.X := complex_connected r X
  have := D.π.isIntegral_of_smooth
  have q : (Sp.map r).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt r := by rw [Sp.map_pt,Sp.toRingHom_pt];rfl
  let a := c.openSub _ U rfl
  let e : Z.ratPt ≃ₜ (X.openSub U).pt (Sp.pt r) := a.pb.anHomeomorph q
  let l := X.openImm U
  refine ⟨Z,b,hb,l.pt ∘ e,?_,i.hom.isOpenEmbedding.preirreducibleSpace,?_,
    renders S b hb l r a.hom a.pb (c.openSub_imm _ U rfl).symm,
    (l.isOpenEmbedding_pt _).comp e.isOpenEmbedding,?_,?_,i,inferInstance,rfl⟩
  · rw [← i.over];infer_instance
  · intro z
    rw [← i.over,rdim_comp,rdim_of_etale,zero_add,rdim_baseChange c.pb,dim]
  · intro x
    change l.hom.pt (a.hom.pt x.val) = _
    rw [← Scheme.pt.pt_comp,c.openSub_imm]
  · intro p
    rw [range_comp,e.surjective.range_eq,image_univ,l.mem_range_analytic_pt,eval_ne_zero_iff,
      ← (S.reg none _).mem_unitOpen]
    exact ⟨by rintro ⟨x,e'⟩;rw [← e'];exact x.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

#print axioms domain
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
