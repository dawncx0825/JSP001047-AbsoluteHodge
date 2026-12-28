module
public import Bridge.ChartFamily
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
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

def total (Y : SchFT ℂ) (d : ι → Y.X.Raw) :
    (Y.baseChange (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).X.Raw :=
  ∑ i, (Y.baseChange (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).π.spCoord
    (MvPolynomial.X i) * (Y.cart (Sp.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ))).hom.rawMap (d i)

variable {K : Type} [Field K] (v : ι → ℂ) (s : Sp ℂ)
variable {T : SchFT (MvPolynomial ι ℂ)} (x : T.X.pt K) (a : T.π.Tangent x)
   (center : T.π x.support = Sp.map (MvPolynomial.eval v) s)

omit [Fintype ι] in
include center in
theorem vert (i : ι) : a.dualPt.eval (T.π.spCoord (MvPolynomial.X i)) =
    a.dualPt.eval (T.π.spCoord (MvPolynomial.C (v i))) := by
  let p := MvPolynomial.X i - MvPolynomial.C (v i)
  have ev : x.eval (T.π.spCoord p) = 0 := by
    by_contra ne
    have e := (x.eval_ne_zero_iff _).mp ne
    rw [spCoord_def,isUnit_rawMap,center,Sp.raw_unit_iff] at e
    apply e
    change MvPolynomial.eval v p ∈ (s : PrimeSpectrum ℂ).asIdeal
    simp [p]
  have e : a.dualPt.eval (T.π.spCoord p) = 0 := by
    rw [spCoord_def,Tangent.eval_dualPt,Tangent.raw_base]
    rw [← spCoord_def,ev]
    rfl
  unfold p at e
  rwa [map_sub,map_sub,sub_eq_zero] at e

theorem vert_total (d : ι → Y.X.Raw)
    (y : (A₀).X.pt K) (b : (A₀).π.Tangent y)
    (h : (A₀).π y.support = Sp.map (MvPolynomial.eval v) s) :
    b.dualPt.eval ((p₀).rawMap (Y.π.linCombo v d)) = b.dualPt.eval (total Y d) := by
  have e (i) : (p₀).rawMap (Y.π.spCoord (v i)) = (A₀).π.spCoord (MvPolynomial.C (v i)) := by
    rw [← comp_spCoord,(Y.cart (Sp.map π₀)).pb.w,spCoord_comp_map]
  simp only [linCombo,total,map_sum,map_mul,e,vert v s y b h]

#print axioms vert_total
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
