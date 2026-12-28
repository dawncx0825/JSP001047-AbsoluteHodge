module
public import Bridge.K1Choose
public import Bridge.ScreenPPCost

/-! From the single-diagram estimate, with logarithmic ticket budget,
to the full growing-prefix specialization. No countable completeness
of the ultrafilter is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds Filter Topology

universe v
variable [Digit] {ι I : Type} {V : Chapel} {u : Ultrafilter ι}
    {a : ι → Hour V I} {C : ι → Type v}
    (b : Purchase C) (k : LogScale u) (t : Therm)
    (sees : (∀ i, C i) → EvaluationWindow a → Prop)

abbrev Desc (a : ι → Hour V I) (i : ι) := Diagram V.RankI (a i).SectorChart

def Test (f : Format) (H δ ε : ℝ) (i : ι) (d : Desc a i) (c : C i) : Prop :=
  ∀ (m : ∀ i, C i), m i = c → ∀ x y : EvaluationWindow a, sees m x → sees m y →
  ∀ (Y : ℂ → x.arch i d.Y) (Z : ℂ → y.arch i d.Y),
  SpecAt t.width (k.height i) (k.height i ^ d.β) H ε
    (fun z θ => d.sample t.width (x.sings t k.height f.C i z θ)) Y →
  SpecAt t.width (k.height i) (k.height i ^ d.β) H ε
    (fun z θ => d.sample t.width (y.sings t k.height f.C i z θ)) Z →
  Arena.D (Y 0) (Y 0) ≤ ε * Real.log (k.height i) →
  Arena.D (Z 0) (Z 0) ≤ ε * Real.log (k.height i) →
  |d.cost (k.height i) (Y 0) - d.cost (k.height i) (Z 0)| ≤ δ

def LocalEstimate (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H δ : ℝ, 0 < H → 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∀ᶠ i in (u : Filter ι),
    ∀ d : Desc a i, d.Fits f (k.height i) →
      b.can i (r / Real.log (k.height i)) (Test k t sees f H δ ε i d)

def bound (n : ℕ) : ℝ := (n:ℝ) + 1

def Checks (s : Collection a) (n : ℕ) (ε : ℝ) (i : ι) (c : C i) : Prop :=
  ∀ r : Fin (tally k.height s i),
    Test k t sees s.fmt (bound n) (1 / bound n) ε i (s.row r.val i) c

theorem edged [Arena.Facts] {α : ℝ} (big : ∀ i, 2 ≤ k.height i)
    (ht : 0 ≤ t.width)
    (quiet : ∀ m x, sees m x → ∀ (d : ∀ i, Desc a i) (r : ℝ),
      PP.Quiet u t.width k.height d (x.sings t k.height r))
    (localEstimate : LocalEstimate b k t sees α) : Edged k t α sees := by
  intro D _ s valid
  have bpos (n) : 0 < bound n := by unfold bound; positivity
  choose ε he hc using fun (x : D × ℕ) =>
    localEstimate (s x.1).fmt (valid x.1).fmt (bound x.2) (1 / bound x.2)
      (bpos x.2) (one_div_pos.mpr (bpos x.2))
  let R := fun x : D × ℕ => Checks k t sees (s x.1) x.2 (ε x)
  have cheap (x) (r : ℝ) (hr : 0 < r) : ∀ᶠ i in (u : Filter ι), b.can i r (R x i) := by
    filter_upwards [hc x r hr] with i hi
    have hlog : 0 < Real.log (k.height i) := Real.log_pos (by linarith [big i])
    apply b.weaken (b.combine (P := fun j : Fin (tally k.height (s x.1) i) =>
      Test k t sees (s x.1).fmt (bound x.2) (1 / bound x.2) (ε x) i ((s x.1).row j.val i))
        (fun j => hi _ (tally_fits _ _ _ j.val j.isLt)))
    rw [Fintype.card_fin,← mul_div_assoc,div_le_iff₀ hlog,mul_comm r]
    exact mul_le_mul_of_nonneg_right
      (le_trans (Nat.cast_le.mpr (tally_le _ _ _)) (Nat.floor_le hlog.le)) hr.le
  obtain ⟨m,hm⟩ := choose_countable b (tendsto_nat_floor_atTop.comp k.log.grows) R cheap
  refine ⟨m,?_⟩
  intro z x y hx hy d hd H H' _ _ Y Z hY hZ
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max H H') r⁻¹)
  have hmax : max (max H H') r⁻¹ < bound n := hn.trans (by unfold bound; linarith)
  obtain ⟨h,hrn⟩ := max_lt_iff.mp hmax
  have lt : 1 / bound n < r := by
    rw [one_div]
    exact (inv_lt_comm₀ (bpos n) hr).mpr hrn
  have h₁ := (max_lt_iff.mp h).1
  have h₂ := (max_lt_iff.mp h).2
  have hk : ∀ᶠ i in (u : Filter ι), 1 < k.height i :=
    Eventually.of_forall fun i => one_lt_two.trans_le (big i)
  have fit : ∀ᶠ i in (u : Filter ι), (d i).Fits (s z).fmt (k.height i) := by
    filter_upwards [hd] with i hi
    obtain ⟨j,hj,eq⟩ := hi
    rw [eq]
    exact tally_fits _ _ _ _ hj
  have cy := PP.center_small hk ht fit hY (quiet m x hx _ _) (he (z,n))
  have cz := PP.center_small hk ht fit hZ (quiet m y hy _ _) (he (z,n))
  filter_upwards [hm (z,n),hd,hY _ (he (z,n)),hZ _ (he (z,n)),cy,cz] with i hi hdi hY hZ sy sz
  obtain ⟨j,hj,eq⟩ := hdi
  have Htest : Test k t sees (s z).fmt (bound n) (1 / bound n) (ε (z,n)) i (d i) (m i) := by
    rw [eq]
    exact hi ⟨j,hj⟩
  have kn : 0 ≤ k.height i := by linarith [big i]
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (Htest m rfl x y hx hy _ _
    (hY.weaken (mul_le_mul_of_nonneg_right h₁.le kn) le_rfl (Set.Subset.refl _))
    (hZ.weaken (mul_le_mul_of_nonneg_right h₂.le kn) le_rfl (Set.Subset.refl _)) sy.2 sz.2) lt

end AbsoluteHodge.Bridge.K1
