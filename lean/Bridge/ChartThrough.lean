module
public import Bridge.ChartStable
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


theorem fiber_square (v : ι → ℂ) (d : ι → Y.X.Raw) :
    ∃ i : Y.X ⟶ (A₀).X, IsPullback i Y.π (A₀).π (Sp.map (MvPolynomial.eval v)) ∧
      i ≫ (p₀) = 𝟙 _ ∧ i.rawMap (total Y d) = Y.π.linCombo v d := by
  let a := Sp.map (MvPolynomial.eval v)
  have ea : a ≫ Sp.map π₀ = 𝟙 _ := by
    have h : (MvPolynomial.eval v).comp π₀ = RingHom.id ℂ := RingHom.ext fun x => MvPolynomial.eval_C x
    rw [← Sp.map_comp,h,Sp.map_id]
  have h : 𝟙 Y.X ≫ Y.π = (Y.π ≫ a) ≫ Sp.map π₀ := by simp [ea]
  let p := (Y.cart (Sp.map π₀)).pb
  let i := p.lift _ _ h
  have e : i ≫ (p₀) = 𝟙 _ := p.lift_fst ..
  have f : i ≫ (A₀).π = Y.π ≫ a := p.lift_snd ..
  refine ⟨i,IsPullback.of_right ?_ f p,e,?_⟩
  · rw [e,ea]
    exact .of_horiz_isIso ⟨by simp⟩
  unfold total linCombo
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,← comp_spCoord,f,spCoord_comp_map,MvPolynomial.eval_X]
  rw [← RingHom.comp_apply,← comp_rawMap,e,id_rawMap,RingHom.id_apply]

theorem reg_total {L : Y.X.Line} {d : ι → Y.X.Raw} (reg : ∀ i, L.Reg (d i)) :
    ((p₀).lineMap L).Reg (total Y d) :=
  (A₀).π.reg_sum_spCoord (fun i => (reg i).pull (p₀)) _

theorem valid {p : Λ} {I : (A₀).X.IdealSheafData} {d : ι → Y.X.Raw}
    (st : ∀ x, I.stalk x = Ideal.span {total Y d x})
    (h : ∀ x, IsUnit (Sp.raw p ((A₀).π x)) → (A₀).π.SNCAt x (fun _ : Unit => I))
    (v : ι → ℂ) (hv : MvPolynomial.eval v p ≠ 0) :
    ∃ J : Y.X.IdealSheafData, Y.π.SNC (fun _ : Unit => J) ∧
      ∀ z, J.stalk z = Ideal.span {Y.π.linCombo v d z} := by
  obtain ⟨i,pb,_,e⟩ := fiber_square v d
  refine ⟨I.comap i, snc_iff.mpr (fun z => (h (i z) ?_).baseChange pb),?_⟩
  · rw [← comp_apply,pb.w,comp_apply,Sp.raw_unit_iff]
    intro a
    exact (Y.π z : PrimeSpectrum ℂ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (show MvPolynomial.eval v p ∈ (Y.π z : PrimeSpectrum ℂ).asIdeal from a) hv.isUnit)
  · intro z
    rw [stalk_section i st,e]

#print axioms fiber_square
#print axioms valid
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
