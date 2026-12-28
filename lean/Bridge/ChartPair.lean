module
public import Bridge.ChartSlice
public import Bridge.ChartProper
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open IsLocalRing LineBundle Scheme.IdealSheafData MumfordTate.M.Cultivation
set_option maxHeartbeats 1600000
local notation "Λ" => MvPolynomial ι ℂ
local notation "π₀" => (MvPolynomial.C : ℂ →+* Λ)
local notation "A₀" => Y.baseChange (Sp.map π₀)
local notation "p₀" => SFT.Cart.hom (Y.cart (Sp.map π₀))

local notation "τ₀" => Sp.pt (RingHom.id ℂ)

theorem solve_pair (x : (A₀).X.pt ℂ) (v : ι → ℂ)
    (h : (A₀).π.pt x = (Params.mkPt (τ₀) v).val) :
    ∃ y : Y.ratPt, (pair Y ι (y,v)).val = x := by
  have e : Y.π.pt ((p₀).pt x) = τ₀ := by
    rw [← Scheme.pt.pt_comp,(Y.cart (Sp.map π₀)).pb.w,Scheme.pt.pt_comp,h]
    exact (Params.mkPt (τ₀) v).property
  let y : Y.ratPt := ⟨_,e⟩
  refine ⟨y,(Y.cart (Sp.map π₀)).pb.pt_ext ?_ ?_⟩
  · exact pair_fst y v
  · exact (pair_snd y v).trans h.symm

open Disk.Arc
omit [Fintype ι] in
theorem cont_component : Continuous (component : Space ι → Option ι → ℂ) := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_snd
  · exact (continuous_apply i).comp continuous_fst

omit [Fintype ι] in
theorem emb_component : IsEmbedding (component : Space ι → Option ι → ℂ) := by
  let g : (Option ι → ℂ) → Space ι := fun u => (fun i => u (some i),u none)
  have cg : Continuous g := (continuous_pi fun i => continuous_apply (some i)).prodMk (continuous_apply none)
  exact IsEmbedding.of_comp cont_component cg (Homeomorph.refl (Space ι)).isEmbedding

#print axioms solve_pair
#print axioms emb_component
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
