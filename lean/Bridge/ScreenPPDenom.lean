module
public import Bridge.ScreenPPAimed

/-! Clear denominators in weighted linear splittings of integral matrices.
Direct elimination preserves the zero pattern and subpower bounds. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter FlagInterpolation

variable {Ω I J : Type} {u : Ultrafilter Ω} {K : LogScale u} [Fintype J]

/-- Eliminate one equation at a time without division. All coefficients
remain subpower and forbidden entries stay zero throughout. -/
lemma clear_system (s : Finset I) (p : J → Prop)
    (a : I → J → UltraGerm u ℤ) (b : I → UltraGerm u ℤ)
    (ha : ∀ i j, K.Sub (a i j)) (hb : ∀ i, K.Sub (b i))
    (c : J → UltraGerm u ℂ) (hc : ∀ j, p j → c j = 0)
    (he : ∀ i ∈ s, ∑ j, c j * glow u (a i j) = glow u (b i)) :
    ∃ (d : UltraGerm u ℤ) (x : J → UltraGerm u ℤ),
      d ≠ 0 ∧ K.Sub d ∧ (∀ j, K.Sub (x j)) ∧ (∀ j, p j → x j = 0) ∧
      ∀ i ∈ s, ∑ j, x j * a i j = d * b i := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact ⟨1,0,one_ne_zero,K.sub_one,fun _ => K.good_zero,fun _ _ => rfl,by simp⟩
  | @insert k s _ ih =>
    by_cases hp : ∃ j, ¬ p j ∧ a k j ≠ 0
    · obtain ⟨j,hj,hj'⟩ := hp
      let A := fun i l => a k j * a i l - a i j * a k l
      let D := fun i => a k j * b i - a i j * b k
      have hA : ∀ i l, K.Sub (A i l) :=
        fun i l => ((ha k j).mul (ha i l)).sub ((ha i j).mul (ha k l))
      have hD : ∀ i, K.Sub (D i) :=
        fun i => ((ha k j).mul (hb i)).sub ((ha i j).mul (hb k))
      have e : ∀ i ∈ s, ∑ l, c l * glow u (A i l) = glow u (D i) := by
        intro i hi
        simp only [A,D,map_sub,map_mul,mul_sub,Finset.sum_sub_distrib]
        simp_rw [mul_left_comm (c _) (glow u (a k j)),mul_left_comm (c _) (glow u (a i j))]
        rw [← Finset.mul_sum,← Finset.mul_sum,he i (Finset.mem_insert_of_mem hi),
          he k (Finset.mem_insert_self ..)]
      obtain ⟨d,x,hd,hd',hx,hx',eq⟩ := ih A D hA hD e
      let z := d * b k - ∑ l, x l * a k l
      have hz : K.Sub z := (hd'.mul (hb k)).sub (K.good_sum fun l _ => (hx l).mul (ha k l))
      refine ⟨d * a k j,fun l => a k j * x l + if l = j then z else 0,
        mul_ne_zero hd hj',hd'.mul (ha k j),fun l => ((ha k j).mul (hx l)).add ?_,
        fun l h => ?_,fun i hi => ?_⟩
      · split
        · exact hz
        · exact K.good_zero
      · have ne : l ≠ j := by rintro rfl; contradiction
        simp [hx' l h,ne]
      · simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum]
        rcases Finset.mem_insert.mp hi with rfl|hi
        · unfold z
          ring
        · have h := eq i hi
          simp only [A,D,mul_sub,Finset.sum_sub_distrib] at h
          simp_rw [mul_left_comm (x _) (a k j),mul_left_comm (x _) (a i j)] at h
          rw [← Finset.mul_sum,← Finset.mul_sum] at h
          unfold z
          linear_combination h
    · push Not at hp
      have zero (y : J → UltraGerm u ℤ) (hy : ∀ j, p j → y j = 0) :
          ∑ j, y j * a k j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : p j
        · simp [hy j h]
        · simp [hp j h]
      have bk : b k = 0 := by
        apply glow_injective u
        rw [map_zero,← he k (Finset.mem_insert_self ..)]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : p j
        · simp [hc j h]
        · simp [hp j h]
      obtain ⟨d,x,hd,hd',hx,hx',eq⟩ := ih a b ha hb
        (fun i hi => he i (Finset.mem_insert_of_mem hi))
      refine ⟨d,x,hd,hd',hx,hx',fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [zero x hx',bk,mul_zero]
      · exact eq i hi

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
private lemma sub_product (s : Finset I) (d : I → UltraGerm u ℤ) (hd : ∀ i, K.Sub (d i)) :
    K.Sub (∏ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using K.sub_one (A := ℤ)
  | @insert i s hs ih =>
    rw [Finset.prod_insert hs]
    exact (hd i).mul ih

lemma clear_rows {f : Matrix J I (UltraGerm u ℤ)}
    {g : Matrix I J (UltraGerm u ℂ)} {w : I → ℤ} {v : J → ℤ}
    (hf : K.All .sub f) (hw : Weighted v w g) (hg : g * f.map (glow u) = 1) :
    ∃ (d : UltraGerm u ℤ) (m : Matrix I J (UltraGerm u ℤ)),
      d ≠ 0 ∧ K.Sub d ∧ K.All .sub m ∧ Weighted v w m ∧ m * f = d • 1 := by
  have hs (i : I) := clear_system (K := K) Finset.univ (fun j => v j < w i)
    (fun k j => f j k) (fun k => (1 : Matrix I I (UltraGerm u ℤ)) i k)
    (fun k j => hf j k) (fun k => (LogScale.All.sub_one (r := K) (A := ℤ)) i k)
    (g i) (fun j hj => (weighted_iff v w g).mp hw hj)
    (fun k _ => by
      simpa only [mul_apply,Matrix.map_apply,one_apply,apply_ite (glow u),map_zero,map_one] using
        congrArg (· i k) hg)
  choose d x hd he hx hz eq using hs
  let y i := ∏ k ∈ Finset.univ.erase i, d k
  refine ⟨∏ i, d i, Matrix.of (fun i j => y i * x i j),
    Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), sub_product _ _ he,
    fun i j => (sub_product _ _ he).mul (hx i j), (weighted_iff ..).mpr ?_, ?_⟩
  · intro i j h
    simp [hz i j h]
  · ext i k
    simp only [mul_apply, of_apply, mul_assoc, ← Finset.mul_sum,eq i k (Finset.mem_univ k),
      Matrix.smul_apply,smul_eq_mul]
    rw [← mul_assoc, show y i * d i = ∏ j, d j from
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

lemma clear_columns {f : Matrix I J (UltraGerm u ℤ)}
    {g : Matrix J I (UltraGerm u ℂ)} {w : I → ℤ} {v : J → ℤ}
    (hf : K.All .sub f) (hw : Weighted w v g) (hg : f.map (glow u) * g = 1) :
    ∃ (d : UltraGerm u ℤ) (m : Matrix J I (UltraGerm u ℤ)),
      d ≠ 0 ∧ K.Sub d ∧ K.All .sub m ∧ Weighted w v m ∧ f * m = d • 1 := by
  have hw' : Weighted (-v) (-w) gᵀ := by
    rw [weighted_iff] at hw ⊢
    exact fun _ _ h => hw (neg_lt_neg_iff.mp h)
  have hg' : gᵀ * fᵀ.map (glow u) = 1 := by
    simpa only [transpose_mul,transpose_one,transpose_map] using congrArg Matrix.transpose hg
  obtain ⟨d,m,hd,he,hm,hw,eq⟩ := clear_rows (K := K) (f := fᵀ) (fun i j => hf j i) hw' hg'
  refine ⟨d,mᵀ,hd,he,fun i j => hm j i,?_,?_⟩
  · rw [weighted_iff] at hw ⊢
    exact fun _ _ h => hw (neg_lt_neg h)
  · simpa only [transpose_mul,transpose_smul,transpose_one,transpose_transpose] using
      congrArg Matrix.transpose eq

end AbsoluteHodge.Bridge.PP
