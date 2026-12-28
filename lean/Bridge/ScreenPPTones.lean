module
public import Bridge.ScreenPPPass
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.RepeatedProducts

/-! Separate two conjugate queries into their real coordinates and identify the two tests on a doubled real state. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand Arena
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {I : Type} [Fintype I] {x : Raw B.deep (FullLabels I)}
    {q p : Query I} {m : ∀ i, Meter (B.arena i)}
lemma scan_add (s : AsymptoticMeasurements B.U K.height m)
    (h : scan K m t x q) (g : scan K m t x p) : scan K m t x (q+p) := by
  intro Q _ w hw bd
  obtain ⟨_,L⟩ := s.laws
  apply faint_of_bound (faint_add (h Q w hw bd) (g Q w hw bd))
  exact .of_forall fun i => ⟨(L _).nonneg .., (L _).toneAdd _ _ (ask q) (ask p) _⟩

omit [B.VanishingBatch] in
lemma scan_mul (h : scan K m t x q) (c : ℂ) : scan K m t x (c • q) := by
  rintro Q _ w hw ⟨d,bd⟩
  let v i j := c * w i j
  have a (i) : EvenList (v i) := by
    obtain ⟨e,he⟩ := hw i
    exact ⟨e,fun j => by simp [v,he]⟩
  have b (i j) : ‖v i j‖ ≤ ‖c‖ * d := by
    unfold v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bd i j) (norm_nonneg c)
  apply (h Q v a ⟨_,b⟩).congr
  intro i
  have eq : tone (ask (B := radial i.2) (c • q)) (w i) =
      tone (ask (B := radial i.2) q) (v i) := by
    funext x j
    simp [tone,ask,v,mul_left_comm, mul_assoc]
  exact congrArg (fun z => (m i.1).fee t.u (x i) z / _) eq.symm

lemma two_tones (s : AsymptoticMeasurements B.U K.height m)
    {y : Raw B.deep (FullLabels Duo)} (h : scan K m t y plusQ) (g : scan K m t y minusQ)
    (j : Duo) : scan K m t y (coordQ j) := by
  rcases j with ⟨⟨⟩,_|_⟩
  · have e : coordQ ((),false) = (1/2 : ℂ) • (plusQ+minusQ) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [plusQ,minusQ,pairQ]
      ring
    rw [e]
    exact scan_mul (scan_add s h g) _
  · have e : coordQ ((),true) = (-Complex.I/2) • (plusQ+(-1 : ℂ) • minusQ) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [plusQ,minusQ,pairQ]
      linear_combination (coordQ ((),true) z) * Complex.I_sq
    rw [e]
    exact scan_mul (scan_add s h (scan_mul g _)) _

open BundleLabels

omit [Digit] in
def fstPair (X : Type) : (Bool → X) ≃ X × X where
  toFun x := (x false,x true)
  invFun p b := if b then p.2 else p.1
  left_inv x := funext fun j => by cases j <;> rfl
  right_inv _ := rfl

lemma bool_pack {A : Arena} {X : Type} (x : A X) :
    packPi (fun _ : Bool => x) = run (fstPair X).symm (x ⊠ x) := by
  apply BundleLabels.label_injective
  rw [label_run, label_pack, label_packPi, Fintype.prod_bool, mul_comm]
  rfl

lemma price_real {A : Arena} [A.Fold] [A.FlagInterpolation]
    {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (L : m.Laws k toll)
    (x : StateSpace A t Unit) (n : ℕ) (j : Duo) {Q : Type} [Alphabet Q] (w : Q → ℂ) :
    m.fee t.u (x.toComplex.rho n) (tone (ask (coordQ j)) w) =
      m.fee t.u (x.rho n) (tone (ask reQ) w) := by
  change m.fee _ (((StateSpace.pile fun _ : Bool => x).reindex (Equiv.prodComm Bool Unit)).rho n) _ = _
  erw [rho_reindex, rho_pile, L.toneRun]
  unfold DigitBand.pile
  erw [L.toneRun, bool_pack, L.toneRun]
  rcases j with ⟨⟨⟩,_|_⟩
  · exact L.toneLeft _ _ _ (ask reQ) _
  · exact L.toneRight _ _ _ (ask reQ) _

lemma scan_real (s : AsymptoticMeasurements B.U K.height m) {f : BandFamily B t Unit}
    (h : scan K m t f.full reQ) (j : Duo) :
    scan K m t f.toComplex.full (coordQ j) := by
  intro Q _ w hw bd
  obtain ⟨_,L⟩ := s.laws
  apply (h Q w hw bd).congr
  exact fun i => congrArg (· / _) (price_real (L i.1) (f i.1) i.2 j (w i)).symm

end AbsoluteHodge.Bridge.PP
