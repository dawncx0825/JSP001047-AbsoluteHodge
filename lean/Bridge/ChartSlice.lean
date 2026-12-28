module
public import Bridge.ChartSmooth
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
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

variable (d : ι → Y.X.Raw)
    {T : Scheme.{0}} {i : T ⟶ (Y.baseChange (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).X}
    (h : i.IsHypersurface (total Y d))
    (z : T.pt ℂ) (v : ι → ℂ)
    (hz : (i ≫ (Y.baseChange (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).π).pt z =
      (Params.mkPt (Sp.pt (.id ℂ)) v).val)
include h hz in
theorem at_slice {J : Y.X.IdealSheafData} (st : ∀ y, J.stalk y = Ideal.span {Y.π.linCombo v d y})
    (sn : Y.π.SNCAt ((p₀) (i z.support)) (fun _ : Unit => J)) :
    (i ≫ (A₀).π).SmoothAt z.support := by
  have := h.closed
  let x := i.pt z
  have eq : x.support = i z.support := support_pt ..
  have e : (A₀).π x.support = Sp.map (MvPolynomial.eval v) (Sp.pt (RingHom.id ℂ)).support := by
    rw [← support_pt,← support_pt,Sp.map_pt,Sp.toRingHom_pt]
    have h' : (A₀).π.pt x = (Params.mkPt (Sp.pt (.id ℂ)) v).val := hz
    rw [h']
    change (Sp.pt (MvPolynomial.eval₂Hom (Sp.pt (RingHom.id ℂ)).toRingHom v)).support = _
    rw [Sp.toRingHom_pt]
    rfl
  have ss : (A₀).π.SNCAt (i z.support) (fun _ : Unit => i.ker) := by
    rw [← eq] at sn ⊢
    refine Seed.sncAt_sameJet x (sn.baseChange (Y.cart (Sp.map π₀)).pb) ?_
    exact fun _ => .inr ⟨_,_,stalk_section _ st _,h.stalk _,fun a =>
      vert_total v _ d x a e⟩
  have he : Function.Injective (id : Unit → Unit) := Function.injective_id
  exact (ss.stratum_range he (m := Empty.elim) (Function.injective_of_subsingleton _)
    (fun _ b => b.elim) iSup_const.symm).smoothAt

#print axioms at_slice
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
