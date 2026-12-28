module
public import Bridge.PolarTransport

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems

variable {I : Type} [Fintype I] [DecidableEq I] {B : Pairing I} {F : Filtration I}

theorem inverse_antipodal (a : Antipodal B 0 F)
    {A : Matrix I I ℚ} (ha : A.map (algebraMap ℚ ℂ) = B.Q) :
    Antipodal (inversePairing B) 0 (fun j => dotPerp (F (1-j))) := by
  let e := LinearEquiv.ofBijective B.Q.mulVecLin
    ⟨mulVec_injective_of_isUnit B.isUnit,mulVec_surjective_iff_isUnit.mpr B.isUnit⟩
  have bar (x : I → ℂ) : e (star x) = star (e x) := by
    change B.Q *ᵥ star x = star (B.Q *ᵥ x)
    rw [← ha]
    ext i
    simp [mulVec,dotProduct]
  apply transport_antipodal (D := inversePairing B) a rfl e bar
  · intro x y
    change star (B.Q *ᵥ x) ⬝ᵥ (B.Q⁻¹ *ᵥ (B.Q *ᵥ y)) = star x ⬝ᵥ (B.Q *ᵥ y)
    rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp B.isUnit),one_mulVec,
      star_mulVec,B.herm.eq,dotProduct_mulVec]
  · intro j x
    change B.Q *ᵥ x ∈ dotPerp (F (1-j)) ↔ x ∈ F j
    have hj := a.2 (1-j) (star x)
    rw [star_star,show (0:ℤ)-(1-j)+1=j by ring] at hj
    rw [mem_dotPerp,hj]
    apply forall_congr'
    intro u
    apply forall_congr'
    intro _
    rw [dotProduct_comm]
    change u ⬝ᵥ (B.Q *ᵥ x) = 0 ↔ star u ⬝ᵥ (B.Q *ᵥ star x) = 0
    change u ⬝ᵥ (e x) = 0 ↔ star u ⬝ᵥ (e (star x)) = 0
    rw [bar,star_dotProduct,star_eq_zero,star_star,dotProduct_comm]

end AbsoluteHodge.Bridge.Disk
