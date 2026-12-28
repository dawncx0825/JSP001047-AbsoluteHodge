module
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtCross
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Arithmetic compatibility of the rational product at a single generic
mark. Adapt Cell.etTrans_cross from MumfordTate/Realization/EtCross
to arbitrary marked routes using Hall.via_full. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory Module
open OAI.NumberTheory.Transcendence Cell MumfordTate
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped Kronecker
set_option maxHeartbeats 1800000

variable {H : Hall} {X Y : Cell (SchFT H.A)} {i j d : ℤ} (h : i+j=d)
    {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] (a : Marking H I X i) (b : Marking H J Y j)
    (c : Marking H L (X ⊗ Y) d) {p : ℕ} [Fact p.Prime]
    {A : ArithmeticSystem p H I} {B : ArithmeticSystem p H J} {C : ArithmeticSystem p H L}

def crossMatrix (s : H.Mark) : Matrix L (I × J) ℚ :=
  LinearMap.toMatrix ((a.b s).tensorProduct (b.b s)) (c.b s)
    (TensorProduct.lift (crossB _ ℚ h))

theorem cross_conj [BettiMarkingLaws] [ArtinKit] (ha : a.DefinesArithmeticTransport A)
    (hb : b.DefinesArithmeticTransport B) (hc : c.DefinesArithmeticTransport C)
    (s t : H.Mark) (σ : ℂ →+* ℂ) (k : ∀ a, σ (H.loc s a) = H.loc t a) :
    (C.tr s t (H.via σ k)).val * (crossMatrix h a b c s).map (algebraMap ℚ ℚ_[p]) =
      (crossMatrix h a b c t).map (algebraMap ℚ ℚ_[p]) *
        ((A.tr s t (H.via σ k)).val ⊗ₖ (B.tr s t (H.via σ k)).val) := by
  let f := (H.loc s).toRingHom
  have here : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc s) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have there : (Sp.map f).pt (Sp.pt σ) = H.seat (H.loc t) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show σ.comp f = (H.loc t).toRingHom from RingHom.ext k)
  have a₁ := X.isCart_bc (Sp.map f)
  have b₁ := Y.isCart_bc (Sp.map f)
  have c₁ := a₁.prod b₁
  have ta := BettiMarkingLaws.conj ha a₁ s t σ k here there (fun _ => rfl)
  have tb := BettiMarkingLaws.conj hb b₁ s t σ k here there (fun _ => rfl)
  have tc := BettiMarkingLaws.conj hc c₁ s t σ k here there (fun _ => rfl)
  have w := ta.pair tb (crossET p h)
  simp only [Function.comp_apply,← Along.etLift_crossB] at w
  unfold crossMatrix
  exact w.square tc
    ((Expresses.toMatrix_lift (a.b s) (b.b s) (c.b s) _).mapₛₗ _)
    ((Expresses.toMatrix_lift (a.b t) (b.b t) (c.b t) _).mapₛₗ _)
    ((c.b t).formsBasis.map_bc (c₁.isBC_etLift ..)).linearIndependent

theorem cross_ar (ha : a.DefinesArithmeticTransport A)
    (hb : b.DefinesArithmeticTransport B) (hc : c.DefinesArithmeticTransport C)
    (s : H.Mark) (hs : Function.Injective (H.loc s)) (x y : H.Mark)
    (r : H.Route (H.loc x) (H.loc y)) :
    (C.tr x y r).val * (crossMatrix h a b c s).map (algebraMap ℚ ℚ_[p]) =
      (crossMatrix h a b c s).map (algebraMap ℚ ℚ_[p]) *
        ((A.tr x y r).val ⊗ₖ (B.tr x y r).val) := by
  let walk (v w : H.Mark) :=
    H.sail ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath v w)).map H.loc)
  let q := ((walk s x).trans r).trans (walk y s)
  have eq {K : Type} [DecidableEq K] [Fintype K] (M : ArithmeticSystem p H K) :
      M.tr s s q = M.tr x y r := by
    unfold q
    rw [M.tr_trans _ y,M.tr_trans _ x]
    have w (v w : H.Mark) : M.tr v w (walk v w) = 1 := M.tr_sail ..
    rw [w,w,one_mul,mul_one]
  obtain ⟨σ,k,e⟩ := H.via_full hs hs q
  rw [← eq C,← eq A,← eq B,← e]
  let := BettiMarkingLaws.holds
  let : ArtinKit := ArtinKit.assembled
  exact cross_conj h a b c ha hb hc s s σ.toRingHom k

#print axioms cross_conj
#print axioms cross_ar
end AbsoluteHodge.Bridge.Affine
