module
public import Bridge.K1Local

/-! A single test uses only two quotient probes. A fixed power saving
at each probe pays for the logarithmic prefix. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds Filter Topology LimitLength

universe v
variable [Digit] {ι I : Type} {V : Chapel} {u : Ultrafilter ι}
    {a : ι → Hour V I} {C : ι → Type v}
    (b : Purchase C) (k : LogScale u) (t : Therm)
    (sees : (∀ i, C i) → EvaluationWindow a → Prop)

def Ray (f : Format) (H δ ε : ℝ) (n : ℕ) (i : ι) (d : Desc a i) (p : Probe d.Y)
    (c : C i) : Prop :=
  ∀ (m : ∀ i, C i), m i = c → ∀ x y : EvaluationWindow a, sees m x → sees m y →
  ∀ (Y : ℂ → x.arch i d.Y) (Z : ℂ → y.arch i d.Y),
  SpecAt t.width (k.height i) (k.height i ^ d.β) H ε
    (fun z θ => d.sample t.width (x.sings t k.height f.C i z θ)) Y →
  SpecAt t.width (k.height i) (k.height i ^ d.β) H ε
    (fun z θ => d.sample t.width (y.sings t k.height f.C i z θ)) Z →
  |p.sought (k.height i) n (Y 0) - p.sought (k.height i) n (Z 0)| ≤ δ

def RayEstimate (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ᶠ i in (u : Filter ι),
    ∀ d : Desc a i, d.Fits f (k.height i) → ∀ p : Probe d.Y,
      b.can i (L * k.height i ^ (1 + α - 2 * f.βlo)) (Ray k t sees f H δ ε n i d p)

lemma power_saving {x : ℝ} (neg : x < 0) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in (u : Filter ι), 2 * (L * k.height i ^ x) ≤ r / Real.log (k.height i) := by
  have h := ((isLittleO_log_rpow_atTop (neg_pos.mpr neg)).tendsto_div_nhds_zero.comp k.grows).const_mul (2 * L)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hr,k.grows.eventually (eventually_gt_atTop 1)] with i hi big
  dsimp only [Function.comp_apply] at hi
  rw [Real.rpow_neg (zero_le_one.trans big.le),div_inv_eq_mul] at hi
  rw [le_div_iff₀ (Real.log_pos big)]
  linarith

theorem of_probes [Arena.Facts] {α : ℝ} (h : RayEstimate b k t sees α) :
    LocalEstimate b k t sees α := by
  intro f valid H δ hH hδ
  let A := Claims.of_prerequisites
  obtain ⟨n,⟨ρ,hρ,modulus⟩,ray⟩ :=
    ((A.modulus t.width ((f.N:ℝ)*f.N) hδ).and (h f valid H hH)).exists
  obtain ⟨ε,L,hε,hL,cheap⟩ := ray ρ hρ
  refine ⟨min ε ρ,lt_min hε hρ,fun r hr => ?_⟩
  have neg : 1 + α - 2 * f.βlo < 0 := sub_neg.mpr valid.gap
  filter_upwards [cheap,power_saving k neg L hr,k.grows.eventually (eventually_gt_atTop 1)]
    with i hcan hs hk
  intro d hd
  let e := Classical.choice (A.finer d.measure)
  let P : Bool → Probe d.Y := fun z => if z then PP.fine e else PP.coarse d.measure
  have useBoth := b.combine (P := fun z : Bool => Ray k t sees f H ρ ε n i d (P z))
    (fun z => hcan d hd (P z))
  rw [Fintype.card_bool,Nat.cast_ofNat] at useBoth
  apply b.mono (b.weaken useBoth hs)
  intro c hc m hi x y hx hy Y Z hY hZ smallY smallZ
  have lg := Real.log_pos hk
  have small := mul_le_mul_of_nonneg_right (min_le_right ε ρ) lg.le
  have compare (z : Bool) : |probe (P z).e (Y 0) n - probe (P z).e (Z 0) n| ≤
      ρ * √(Real.log (k.height i)) := by
    have m1 := hc z m hi x y hx hy Y Z
      (hY.weaken le_rfl (min_le_left _ _) (Set.Subset.refl _))
      (hZ.weaken le_rfl (min_le_left _ _) (Set.Subset.refl _))
    rw [Probe.sought,Probe.sought,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr lg)] at m1
    exact m1
  have width := d.plate.pat.width_le.trans (hd.src.width_le hk.le)
  have hcst := modulus d.measure e lg width (hY.caps _ (specDom_zero _))
    (hZ.caps _ (specDom_zero _)) (smallY.trans small) (smallZ.trans small)
    (compare true) (compare false)
  rw [Diagram.cost,Diagram.cost,← sub_div,abs_div,abs_of_pos lg,div_le_iff₀ lg]
  exact hcst

end AbsoluteHodge.Bridge.K1
