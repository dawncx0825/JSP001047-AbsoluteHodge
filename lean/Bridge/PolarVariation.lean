module
public import Bridge.PolarDual
public import Bridge.OrbitRealBell
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p W I} {B : Pairing I}

private theorem dual_overlaps (g : GL I ℚ) :
    (glDual g).val.map (algebraMap ℚ ℂ) = ((g.val.map (algebraMap ℚ ℂ))⁻¹)ᴴ := by
  have hi : (g.val.map (algebraMap ℚ ℂ))⁻¹ = g⁻¹.val.map (algebraMap ℚ ℂ) := by
    apply inv_eq_left_inv
    rw [← Matrix.map_mul,Units.inv_mul,Matrix.map_one] <;> simp
  rw [hi]
  change g⁻¹.valᵀ.map _ = _
  ext i j
  simp

theorem inverse_polar (h : V.Polar 0 B) : V.dual.Polar 0 (inversePairing B) := by
  obtain ⟨A,ha,hu⟩ := rational_polarization h
  constructor
  · intro x k
    change (V.fiber x).dual.W k = _
    rw [MHS.dual_W,h.weight]
    split_ifs <;> first | exact dotPerp_bot | exact dotPerp_top | omega
  · rw [zpow_zero,one_smul]
    apply isRationalPoint_matrix_iff_range.mpr
    refine ⟨A⁻¹,?_⟩
    change A⁻¹.map _ = B.Q⁻¹
    symm
    apply inv_eq_left_inv
    rw [← ha,← Matrix.map_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.map_one] <;> simp
  · intro x y e
    let g := V.shift x y e
    have hh : (g.val.map (algebraMap ℚ ℂ))ᴴ * B.Q * g.val.map (algebraMap ℚ ℂ) = B.Q :=
      h.isom x y e
    change (inversePairing B).Isom ((glDual g).val.map (algebraMap ℚ ℂ))
    rw [dual_overlaps]
    unfold Pairing.Isom
    change _ * B.Q⁻¹ * _ = B.Q⁻¹
    rw [conjTranspose_conjTranspose,conjTranspose_nonsing_inv,Matrix.mul_assoc,
      ← Matrix.mul_inv_rev,← Matrix.mul_inv_rev,hh]
  · intro x
    change Antipodal _ _ (V.fiber x).dual.F
    simpa only [funext (MHS.dual_F (V.fiber x))] using inverse_antipodal (h.anti x) ha

theorem inverse_variation (h : V.IntegralVariation 0) : V.dual.IntegralVariation 0 := by
  obtain ⟨B,hB⟩ := h.polar
  refine ⟨?_,?_,h.horizontal.dual,_,inverse_polar hB⟩
  · intro s t r
    obtain ⟨g,hg⟩ := h.integral s t r
    exact ⟨glDual g,by rw [map_glDual,hg]; rfl⟩
  · intro s t r
    obtain ⟨g,hg⟩ := h.bettiIntegral s t r
    exact ⟨glDual g,by rw [map_glDual,hg]; rfl⟩

end AbsoluteHodge.Bridge.Disk
