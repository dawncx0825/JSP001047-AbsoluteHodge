module
public import Bridge.BasisSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AntipodalFiltrations

/-! Pull back the polarized frame and its conjugation condition along a rational change of basis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open MumfordTate.Spec IteratedPeriods

variable {n : Type} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {W : Hall} {w : ℤ} {F : Filtration n} {B : Pairing n}
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

def pullPairing (B : Pairing n) (g : GL n ℂ) : Pairing n where
  Q := g.valᴴ * B.Q * g.val
  herm := by rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    B.herm.eq,mul_assoc]
  isUnit := (g.isUnit.star.mul B.isUnit).mul g.isUnit
  L := B.L

lemma pullPairing_positive (g : GL n ℂ) (h : B.Positive F) :
    (pullPairing B g).Positive (push g⁻¹.val F) := by
  obtain ⟨d,A,f⟩ := PolarizedFlagFrame.of_positive h
  have r : PolarizedFlagFrame (pullPairing B g) (push g⁻¹.val F) d (g⁻¹.val * A) := by
    refine ⟨(g⁻¹).isUnit.mul f.isUnit, f.step, ?_, ?_⟩
    · rw [push_mul,f.push]
    change _ * (g.valᴴ * B.Q * g.val) * _ = _
    rw [conjTranspose_mul,mul_assoc,mul_assoc,mul_assoc,← mul_assoc g.val,
      Units.mul_inv,one_mul,← mul_assoc g⁻¹.valᴴ,← mul_assoc g⁻¹.valᴴ,← conjTranspose_mul,Units.mul_inv,
      conjTranspose_one,one_mul,← mul_assoc,f.diag]
  exact r.positive

lemma pullPairing_anti (g : GL n ℚ) (h : Antipodal B w F) :
    Antipodal (pullPairing B (betti g)) w (push (betti g)⁻¹.val F) := by
  let G := betti g
  refine ⟨pullPairing_positive _ h.1,?_⟩
  intro p v
  have st : star (G.val *ᵥ v) = G.val *ᵥ star v := by
    ext i
    simp [G,Matrix.mulVec,dotProduct]
  have mem (x : n → ℂ) (i : ℤ) : x ∈ push G⁻¹.val F i ↔ G.val *ᵥ x ∈ F i := by
    conv_lhs => rw [← one_mulVec x,← G.inv_val,← mulVec_mulVec]
    exact mulVec_mem_push_iff (G⁻¹).isUnit
  have eq (x : n → ℂ) : (pullPairing B G).h x v = B.h (G.val *ᵥ x) (G.val *ᵥ v) := by
    change star x ⬝ᵥ (G.valᴴ * B.Q * G.val) *ᵥ v = star (G.val *ᵥ x) ⬝ᵥ B.Q *ᵥ _
    rw [adjoint_dot,mulVec_mulVec,mulVec_mulVec]
  change star v ∈ push G⁻¹.val F _ ↔ ∀ x ∈ push G⁻¹.val F p, (pullPairing B G).h x v = 0
  simp only [mem,eq,← st,h.2]
  exact ⟨fun t x => t _,fun t x => by obtain ⟨y,rfl⟩ := mat_surj G.isUnit x; exact t y⟩

end AbsoluteHodge.Bridge.Disk
