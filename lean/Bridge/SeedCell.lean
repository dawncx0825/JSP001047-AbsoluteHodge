module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Sampling
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.SamplePoints

/-! Sampling in one connected sign cell. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter MvPolynomial SignType OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds Heights.Bit
open scoped Topology
variable {ι : Type}

def sameSigns (q : ℝ) (x y : ι → ℝ) : Prop :=
  ∀ P : MvPolynomial ι ℂ, LowPoly q P →
    sign (eval (fun i => (y i : ℂ)) P).re = sign (eval (fun i => (x i : ℂ)) P).re ∧
    sign (eval (fun i => (y i : ℂ)) P).im = sign (eval (fun i => (x i : ℂ)) P).im

theorem sample_signs (ι : Type) [Fintype ι] :
    ∃ N : ℕ, ∀ q : ℝ, Nat.card ι + (4:ℝ) ≤ q →
      ∀ x : ι → ℝ, ∃ S : Set (ι → ℝ), x ∈ S ∧ IsPreconnected S ∧
        (∀ y ∈ S, sameSigns q x y) ∧ ∃ y ∈ S, Low (q^N) (fun i => (y i : ℂ)) := by
  obtain ⟨N,hN⟩ := Sampling.of_prerequisites ι
  refine ⟨N,fun q hq x => ?_⟩
  let U := {y | sameSigns q x y}
  have hu : Table q U := by
    intro y hy z hz P hp
    exact ⟨(hz P hp).1.trans (hy P hp).1,(hz P hp).2.trans (hy P hp).2⟩
  have hx : x ∈ U := fun _ _ => ⟨rfl,rfl⟩
  exact ⟨connectedComponentIn U x,mem_connectedComponentIn hx,
    isPreconnected_connectedComponentIn,fun _ h => connectedComponentIn_subset _ _ h,
    hN q hq U hu x hx⟩

theorem fixed_test (i : ι) (a : ℚ) :
    ∀ᶠ q : ℝ in atTop, LowPoly q (X i - C (a : ℂ)) := by
  classical
  let P : MvPolynomial ι ℂ := X i - C (a : ℂ)
  obtain ⟨B,hB⟩ := (P.support.finite_toSet.image (fun d => Arith.height (P.coeff d))).bddAbove
  let E : IntermediateField ℚ ℂ := ⊥
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (Arith.height (0:ℂ)),
    eventually_ge_atTop (P.totalDegree : ℝ),eventually_ge_atTop (Module.finrank ℚ E : ℝ)]
    with q hb h0 hd hf
  refine ⟨hd,E,inferInstance,hf,?_,?_⟩
  · intro d
    dsimp only
    rw [coeff_sub,coeff_X,coeff_C]
    apply E.sub_mem
    · split_ifs <;> simp
    · split_ifs
      · exact_mod_cast E.algebraMap_mem a
      · exact E.zero_mem
  · intro d
    change Arith.height (P.coeff d) ≤ q
    by_cases h : d ∈ P.support
    · exact (hB ⟨d,h,rfl⟩).trans hb
    rw [notMem_support_iff.mp h]
    exact h0


theorem sameSigns.limit {β : Type*} {l : Filter β} {q : β → ℝ} {f g : β → ι → ℝ}
    {x : ι → ℝ} (hq : Tendsto q l atTop) (hf : Tendsto f l (𝓝 x))
    (h : ∀ᶠ n in l, sameSigns (q n) (f n) (g n)) : Tendsto g l (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have lim := tendsto_pi_nhds.mp hf i
  have same (a : ℚ) : ∀ᶠ n in l, sign (g n i - (a:ℝ)) = sign (f n i - (a:ℝ)) := by
    filter_upwards [hq.eventually (fixed_test i a),h] with n hn hs
    simpa using (hs _ hn).1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,har,hr⟩ := exists_rat_btwn ha
    filter_upwards [same r,lim.eventually (lt_mem_nhds hr)] with n hn ht
    exact har.trans (sub_pos.mp (sign_eq_one_iff.mp (hn.trans (sign_pos (sub_pos.mpr ht)))))
  · intro a ha
    obtain ⟨r,hr,hra⟩ := exists_rat_btwn ha
    filter_upwards [same r,lim.eventually (gt_mem_nhds hr)] with n hn ht
    exact (sub_neg.mp (sign_eq_neg_one_iff.mp (hn.trans (sign_neg (sub_neg.mpr ht))))).trans hra

end AbsoluteHodge.Bridge.SeedRetention

