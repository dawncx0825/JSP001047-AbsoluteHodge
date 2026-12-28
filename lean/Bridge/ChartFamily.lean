module
public import Bridge.ChartMap
public import Bridge.RelativeCoefficients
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

open Scheme.IdealSheafData
variable {d : Option ι → X.X.Raw} (S : System X L d)
    (r : K →+* ℂ)
local notation "Z₁" => X.baseChange (Sp.map r)
local notation "c₁" => X.cart (Sp.map r)

def regular (X : SchFT K) (r : K →+* ℂ) (d : Option ι → X.X.Raw) : Set (Space ι) :=
  {v | ∃ I : (X.baseChange (Sp.map r)).X.IdealSheafData, (X.baseChange (Sp.map r)).π.SNC (fun _ : Unit => I) ∧
    ∀ y, I.stalk y = Ideal.span {(linearSection (X.baseChange (Sp.map r)) (fun i => (X.cart (Sp.map r)).hom.rawMap (d i)) v) y}}

variable (b : Y.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z)))
local notation "p₁" => perturb S b hb

theorem critical_bad (e : ∃ i : Y ⟶ X.baseChange (Sp.map r),
    IsOpenImmersion i.hom ∧ b = i.hom ≫ (X.cart (Sp.map r)).hom)
    (v : ι → ℂ) (x : Y.ratPt) (hc : Y.π.Critical x.val ((p₁).fiber v)) :
    (v,value (p₁) v x) ∉ regular X r d := by
  obtain ⟨i,oi,eq⟩ := e
  let t := value (p₁) v x
  rintro ⟨I,sn,st⟩
  have h : Y.π.SNC (fun _ : Unit => I.comap i.hom) := by
    rw [← i.over]; exact sn.precomp _
  let g := (p₁).fiber v + Y.π.spCoord (-t)
  have cut (y) : (I.comap i.hom).stalk y = Ideal.span {g y} := by
    rw [stalk_section _ st]
    have f : i.hom.rawMap (linearSection (Z₁) (fun j => (c₁).hom.rawMap (d j)) (v,t)) =
        g * - b.rawMap (d none) := by
      unfold g
      rw [identity S b hb v t]
      simp only [linearSection,map_sum,map_mul,← comp_spCoord,i.over]
      rw [eq,comp_rawMap];rfl
    rw [f,Pi.mul_apply,Ideal.span_singleton_mul_right_unit]
    exact ((b.isUnit_rawMap ..).mpr (hb y)).neg
  have ev : x.val.eval g = 0 := by
    simp [g,eval_spCoord,x.property,t,value]
  apply not_at_cut h cut x ev
  unfold g
  rwa [spCoord_def,critical_add_base]

#print axioms critical_bad
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
