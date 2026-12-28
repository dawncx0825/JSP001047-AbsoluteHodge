module
public import Bridge.ChartOff
public import Bridge.ChartAxes
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 1400000
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())

set_option backward.isDefEq.respectTransparency false
variable {D J : Y.X.IdealSheafData} {g b : Y.X.Raw} {E : (Y.prod (Params Unit ℂ)).X.IdealSheafData}
    (st : ∀ z, D.stalk z = Ideal.span {b z})
    (sg : ∀ z, J.stalk z = Ideal.span {g z})
    (e : ∀ z, E.stalk z = Ideal.span {linear Y g b z})
local notation "P₁" => SFT.closedSub (R₁) E
local notation "i₁" => SFT.closedImm (R₁) E
local notation "p₁" => (i₁) ≫ SFT.fst Y (A₁)
local notation "D₁" => Scheme.IdealSheafData.comap D (SFT.Hom.hom (p₁))
local notation "d₂" => SFT.closedImm Y D
local notation "J₁" => Scheme.IdealSheafData.comap J (SFT.Hom.hom (d₂))
local notation "i₂" => SFT.closedImm (P₁) (D₁)
local notation "j₂" => SFT.closedImm (SFT.closedSub Y D) (J₁)
local notation "s₀" => Sp.pt (RingHom.id ℂ)

set_option maxHeartbeats 2100000
include st sg e in
theorem total_onto {m : ℕ} [IsProper Y.π] (dim : ∀ y, Y.π.rdim y = m+1)
    (sn : Y.π.SNC (two D J)) {L : Y.X.Line} (amp : L.IsVeryAmple Y.π)
    (hg : L.Reg g) (hb : L.Reg b) :
    Function.Surjective (pullH ℚ ((p₁).an (s₀)) (m:ℤ)) := by
  obtain ⟨u,h⟩ := base_locus st sg e
  have a := affine_cut amp hg sg D
  have t := total_snc sn sg st e
  have k : (P₁).π.SNC (fun _ : Unit => D₁) := by
    have he : (D₁) = (D.comap (f₁)).comap (i₁).hom := comap_comp .. 
    rw [he]
    exact rest (R₁) _ _ t
  have one : Y.π.SNC (fun _ : Unit => D) := sn.restrict (Option.some_injective _)
  have w : (D₁).support.compl = (p₁).hom ⁻¹ᵁ D.support.compl := by rw [support_comap];rfl
  have pb := SFT.isPullback_of_hom ((p₁).isPullback_closedSub D).flip
  have th := divisor (P₁) (D₁) k
  rw [w] at th
  exact infinity_total (RingHom.id ℂ) th (divisor Y D one) pb
    ((p₁).openSub_imm _ D.support.compl le_rfl).symm m (off_axis st e hg hb)
    (j₂) _ (cut_pair dim D J sn) u h

#print axioms total_onto
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
