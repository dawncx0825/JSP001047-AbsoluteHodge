module
public import Bridge.K1DipoleFlux
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs

/-! Scalar two-disc test from the logarithmic dipole.
The lower bound per disc survives division by the cover degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Dipole
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel CAT
open SurfaceMetric SurfaceEnergy Set Filter Topology Metric TopologicalSpace

attribute [local instance] Portage.holds Fresh.holds FluxComparison.holds
  MeromorphicJets.ImmersionExistence.holds

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : Type} [Fintype ι] {P : ι → Port S}

lemma fee_add (h : FluxLaws P) (a : ι → ℝ) (s : ℝ) :
    fee P ((fun _ => s) + a) = fee P a := by
  classical
  have z : influx P (fun _ => s) = 0 := by
    ext i
    rw [h.weigh]
    simp
  rw [h.eqn,h.eqn,h.add,z,zero_add,add_dotProduct]
  have e : (fun _ : ι => s) ⬝ᵥ influx P a = 0 := by
    rw [dotProduct,← Finset.mul_sum,h.row_zero,mul_zero]
  rw [e,zero_add]

lemma fee_poles {Q : ι ⊕ ι → Port S} (h : FluxLaws Q) (s t : ℝ) :
    fee Q (poles s t) = (s-t)^2 * fee Q (poles 0 1) := by
  have e : poles (ι := ι) s t = (fun _ => s) + (t-s) • poles 0 1 := by
    ext x
    cases x <;> simp [poles]
  rw [e,fee_add h,h.scale,sub_sq_comm]

lemma fee_balance {Q : ι ⊕ ι → Port S} (h : FluxLaws Q) :
    fee Q (poles 0 1) = (∑ γ, influx Q (poles 0 1) (.inl γ)) / 2 := by
  have v := h.row_zero (poles 0 1)
  rw [Fintype.sum_sum_type] at v
  rw [h.eqn,dotProduct,Fintype.sum_sum_type]
  simp only [poles,Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul,Finset.sum_const_zero,zero_add] at *
  rw [←eq_neg_of_add_eq_zero_left v]

end
variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
  {r : Roof p} {x y : r.T} {l : ℝ}

lemma raw_fee (world : r.World) (t : Twins U (r.b x) (r.b y) l) :
    Real.pi / (2 * gain r x y l + 12) * Nat.card (deck r.b) / 2 ≤
      fee (r.duo x y l) (poles 0 1) := by
  let := Fintype.ofFinite (deck r.b)
  let P := r.duo x y l
  let Q := r.duo x y (l-6)
  have hp := (Portage.clean r).duo_legal t
  have hq : Legal Q := (Portage.clean r).duo_legal (Portage.twins_mono t (by linarith))
  have pure := Fresh.pure
  have small : fee Q (poles 0 1) ≤ fee P (poles 0 1) := by
    have h := (FluxComparison.rules hp ℝ).shrink (poles 0 1)
      (r := fun _ => -6) (fun _ => by norm_num)
    change fee (puff P (-6)) _ ≤ _ at h
    unfold P at h
    rw [puff_eq,← sub_eq_add_neg] at h
    exact h
  apply le_trans _ small
  rw [fee_balance (Fresh.scalar hq),Nat.card_eq_fintype_card,mul_comm _ (Fintype.card _ : ℝ),
    ←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun γ _ => in_flux world t γ) (by norm_num)

def factor := (2 / Real.pi) * (2 + 12 / Real.log 2)

lemma scalar_ineq {L n k w a : ℝ} (hl : Real.log 2 ≤ L) (hn : 0 < n) (hw : 0 ≤ w)
    (small : Real.pi / (2 * L + 12) * n / 2 ≤ k) (big : w*k ≤ a) :
    w ≤ factor * L * (a / n) := by
  have log2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have pos := log2.trans_le hl
  have e : (2 * L + 12) ≤ (2 + 12 / Real.log 2) * L := by
    rw [add_mul]
    exact add_le_add le_rfl ((div_le_iff₀' (by positivity : 0 < 12 / Real.log 2)).mp
      (by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num : (12:ℝ) ≠ 0)];exact hl))
  have low := (mul_le_mul_of_nonneg_left small hw).trans big
  have ha : 0 ≤ a := le_trans (by positivity) low
  unfold factor
  rw [mul_assoc (2 / Real.pi),mul_comm (2 / Real.pi)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 2 / Real.pi)) (div_nonneg ha hn.le))
  field_simp at low ⊢
  linarith only [low]

theorem scalar_test : ScalarTest.{1} := by
  constructor
  have log2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨factor,by unfold factor; positivity,?_⟩
  intro U cof S top chart p r x y l tw X metric w cat complete disk pure a b z s t hs ht
  have hp := (Portage.clean r).duo_legal tw
  have eq : (fun i => dist (Sum.elim a b i) z) = poles s t := by
    funext i
    cases i with
    | inl i => exact hs i
    | inr i => exact ht i
  have cost := fee_dist_le hp (Sum.elim a b) z
  let := Fintype.ofFinite (deck r.b)
  rw [eq,fee_poles (Fresh.scalar hp)] at cost
  exact scalar_ineq (gain_le tw) (Nat.cast_pos.mpr Nat.card_pos) (sq_nonneg (s-t))
    (raw_fee (Portage.world r cof) tw) cost

end AbsoluteHodge.Bridge.K1.Dipole
