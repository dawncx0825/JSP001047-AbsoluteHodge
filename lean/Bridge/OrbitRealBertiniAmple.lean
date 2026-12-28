module
public import Bridge.OrbitRealBertini
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! Application to very ample complementary factors of a line bundle. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Scheme.Hom
open OAI.NumberTheory.Transcendence LineBundle Filter

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] {X : Scheme.{0}} {f : X ⟶ Sp 𝕜}
    [QuasiCompact f] {κ ι : Type} [Fintype ι] {D : κ → X.IdealSheafData}
    {T : ι → X.IdealSheafData} {M : ι → X.Line} {B : X.Line}
    {t : ι → X.Raw}

omit [Infinite 𝕜] [QuasiCompact f] in
theorem system (L : X.Line) (h : L.IsVeryAmple f) :
    ∃ (η : Type) (_ : Fintype η) (s : η → X.Raw), (∀ i, L.Reg (s i)) ∧
      ∀ x, f.JetSeparatesAt x s := by
  obtain ⟨η,_,s,hs,_⟩ := isVeryAmple_iff.mp h
  exact ⟨η,Fintype.ofFinite _,s,hs.reg,hs.hasCoords.jetSeparatesAt f⟩

theorem ample (h : f.SNC (Sum.elim D T))
    (hd : ∀ x, f.rdim x < 2 * Fintype.card ι)
    (et : ∀ i x, (T i).stalk x = Ideal.span {t i x})
    (rt : ∀ i, (M i).Reg (t i))
    (am : ∀ i, (B * (M i)⁻¹).IsVeryAmple f) :
    ∃ w, (∀ i, (B * (M i)⁻¹).Reg (w i)) ∧ PairSection f D T t w B := by
  choose η fin s hs hj using fun i => system _ (am i)
  let := fin
  exact paired s h hd et rt (fun i => by rw [mul_left_comm,mul_inv_cancel,mul_one]) hs hj

end AbsoluteHodge.Bridge.Disk.Layers
