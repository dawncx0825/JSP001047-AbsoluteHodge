module
public import Bridge.ChartParam
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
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

variable {d : Option ι → X.X.Raw} (S : System X L d)
    (r : K →+* ℂ) [IsProper X.π] {I : X.X.IdealSheafData}
local notation "B₁" => SFT.baseChange X (Sp.map r)
local notation "c₂" => SFT.Cart.hom (SFT.cart X (Sp.map r))

def transverse (Y : SchFT ℂ) (d : Option ι → Y.X.Raw) (v : ι → ℂ) : Prop :=
  ∃ (I J : Y.X.IdealSheafData), Y.π.SNC (fun k : Option Unit => Option.elim k J (fun _ => I)) ∧
    (∀ z, I.stalk z = Ideal.span {d none z}) ∧
    ∀ z, J.stalk z = Ideal.span {Y.π.linCombo v (d ∘ some) z}

include S in
theorem general (sn : X.π.SNC (fun _ : Unit => I))
    (st : ∀ z, I.stalk z = Ideal.span {d none z}) :
    ∃ q : MvPolynomial ι ℂ, q ≠ 0 ∧ ∀ v, MvPolynomial.eval v q ≠ 0 →
      transverse (B₁) (fun i => (c₂).rawMap (d i)) v := by
  obtain ⟨κ,f,s,h,e,b⟩ := S.full
  have pb := (X.cart (Sp.map r)).pb
  have : IsProper (B₁).π := MorphismProperty.of_isPullback (P := @IsProper) pb inferInstance
  have : IsImmersion (prod.lift (B₁).π ((c₂) ≫ h.hom)) :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (isPullback_prodLift_of_isPullback pb _) e
  have hj (x) : (B₁).π.JetSeparatesAt x (fun i => (c₂).rawMap (d (some i))) := by
    apply ((h.hasCoords.comp (c₂)).jetSeparatesAt (B₁).π x).of_subfamily
    intro j
    obtain ⟨i,t⟩ := b j
    exact ⟨i,congrArg _ t⟩
  obtain ⟨q,n,m⟩ := eventually_generalCoefficients.mp ((sn.baseChange pb).bertini
    (reg_zero ((c₂).lineMap L)) (fun i => (S.reg (some i)).pull (c₂)) hj)
  refine ⟨q,n,fun v hv => ?_⟩
  obtain ⟨J,t,u⟩ := m v hv
  simp only [zero_add] at t
  exact ⟨_,J,u,stalk_section (c₂) st,t⟩

#print axioms general
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
