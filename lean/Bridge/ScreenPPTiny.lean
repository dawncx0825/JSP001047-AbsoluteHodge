module
public import Bridge.ScreenPPStrict

/-! Replace multiplication on each finite digit group by a permutation.
The number of possible errors is bounded by the absolute multiplier.
At subpower size the induced relabeling preserves the state length. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation FullBand DigitWindows
open scoped _root_.Topology

variable {Ω I J : Type} {u : Ultrafilter Ω}

lemma finite_replacement {G : Type} [AddCommGroup G] [Finite G] (f : G →+ G) :
    ∃ e : G ≃ G, (Set.range fun x => e x - f x).ncard ≤ Nat.card (G ⧸ f.range) := by
  classical
  let a := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker)
  let b := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.range)
  let c := (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  obtain ⟨k⟩ : Nonempty (f.ker ≃ G ⧸ f.range) := by
    apply Finite.card_eq.mp
    have h := (Nat.card_congr a).symm.trans (Nat.card_congr b)
    rw [Nat.card_prod,Nat.card_prod,Nat.card_congr c,mul_comm (Nat.card (G ⧸ f.range))] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  let h := fun x : G => Quotient.out (k (a x).2) + f x
  have eq (x : G) : QuotientAddGroup.mk' f.range (h x) = k (a x).2 := by
    unfold h
    rw [map_add]
    have zero : QuotientAddGroup.mk' f.range (f x) = 0 :=
      QuotientAddGroup.eq_zero_iff _ |>.mpr ⟨x,rfl⟩
    rw [zero,add_zero]
    exact Quotient.out_eq _
  have inj : Function.Injective h := by
    intro x y e
    have ks := (eq x).symm.trans ((congrArg _ e).trans (eq y))
    unfold h at e
    rw [ks] at e
    have hz := add_left_cancel e
    exact a.injective (Prod.ext (c.injective (Subtype.ext hz)) (k.injective ks))
  let e := Equiv.ofBijective h (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,?_⟩
  have hr (x : G) : e x - f x = Quotient.out (k (a x).2) := add_sub_cancel_right ..
  have sub : (Set.range fun x => e x - f x) ⊆ Set.range (fun q : G ⧸ f.range => Quotient.out q) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(hr x).symm⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

lemma zmod_replacement {n : ℕ} [NeZero n] {d : ℤ} (hd : d ≠ 0) :
    ∃ e : ZMod n ≃ ZMod n, (Set.range fun x => e x - d * x).ncard ≤ d.natAbs := by
  let f := AddMonoidHom.mulLeft (d : ZMod n)
  obtain ⟨e,he⟩ := finite_replacement f
  refine ⟨e,he.trans ?_⟩
  let r := fun x : Fin d.natAbs => (QuotientAddGroup.mk' f.range) (x.val : ZMod n)
  suffices hr : Function.Surjective r by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective r hr
  intro x
  refine QuotientAddGroup.induction_on x fun z => ?_
  let a := (z.val : ℤ)
  have h₀ := Int.emod_nonneg a hd
  have h₁ := Int.emod_lt_abs a hd
  have hh : (a % d).toNat < d.natAbs := by
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg h₀,Int.natCast_natAbs]; exact h₁
  refine ⟨⟨_,hh⟩,QuotientAddGroup.eq.mpr ?_⟩
  refine ⟨((a / d : ℤ) : ZMod n),?_⟩
  change (d : ZMod n) * (↑(a / d) : ZMod n) = -↑((a % d).toNat) + z
  have hz : (a : ZMod n) = z := by simp [a]
  have h : (a % d).toNat + (d : ℤ) * (a / d) = a := by
    rw [Int.toNat_of_nonneg h₀,Int.emod_add_mul_ediv]
  have hc := congrArg (fun t : ℤ => (t : ZMod n)) h
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, hz] at hc
  exact eq_neg_add_iff_add_eq.mpr hc

variable {S : Scale Ω} {K : LogScale S.U}

lemma sub_eval (tr : S.Trace K) {d : Ω → ℤ} (h : K.log.Sub (seqGerm S.U d)) :
    S.eval (fun i => Real.log (d i).natAbs) = 0 := by
  apply S.eval_eq_zero_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(K.sub_log d).mp h (ε / 2) (half_pos hε)] with i hi
  have hn : 0 ≤ S.weight i * Real.log (d i).natAbs :=
    mul_nonneg (tr.weight_pos i).le (Real.log_natCast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  by_cases zd : d i = 0
  · simpa only [zd,Int.natAbs_zero,Nat.cast_zero,Real.log_zero,mul_zero] using hε
  have hm : ((d i).natAbs : ℝ) = ‖d i‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have le := Real.log_le_log (norm_pos_iff.mpr zd) hi
  rw [Real.log_rpow (tr.pos i)] at le
  rw [hm]
  refine (mul_le_mul_of_nonneg_left le (tr.weight_pos i).le).trans_lt ?_
  rw [mul_left_comm,tr.weight_log,mul_one]
  exact half_lt_self hε

variable [Digit]

lemma near_scalar (tr : S.Trace K) (R : Ω → Region) {d : Ω → ℤ}
    (h : K.log.Sub (seqGerm S.U d)) (nz : seqGerm S.U d ≠ 0) :
    ∃ e : ∀ i, Word (R i) ≃ Word (R i),
      S.Near (fun i x => e i x) (fun i x => (d i : Word (R i)) * x) := by
  have n : ∀ᶠ i in S.U, d i ≠ 0 := by
    by_contra! hn
    exact nz (Germ.coe_eq.mpr hn)
  have aux (i : Ω) : ∃ e : Word (R i) ≃ Word (R i),
      d i ≠ 0 → (Set.range fun x => e x - d i * x).ncard ≤ (d i).natAbs := by
    by_cases hi : d i ≠ 0
    · obtain ⟨e,he⟩ := zmod_replacement (n := Digit.val^(R i).len) hi
      exact ⟨e,fun _ => he⟩
    · exact ⟨Equiv.refl _, fun h => False.elim (hi h)⟩
  choose e he using aux
  exact ⟨e,Scale.Thin.of_encard_bound (fun i => (d i).natAbs) (sub_eval tr h).le
    (n.mono fun i hi => Set.encard_le_coe_iff_finite_ncard_le.mpr
      ⟨Set.toFinite _,he i hi⟩)⟩

variable {B : Batch Ω} {k : LogScale B.U} [Fintype I] [DecidableEq I]

lemma near_dual (tr : B.Trace k) (H : Ω → Region) {d : Ω → ℤ}
    (h : k.log.Sub (seqGerm B.U d)) (nz : seqGerm B.U d ≠ 0) :
    ∃ e : ∀ i, Labels ((H i).all (I × Bool)) ≃ Labels ((H i).all (I × Bool)),
      B.Near (fun i x => e i x) (dual H (fun i => d i • (1 : Matrix I I ℤ))) := by
  obtain ⟨e,he⟩ := near_scalar tr H h nz
  refine ⟨fun i => Equiv.piCongrRight (fun _ => e i),?_⟩
  have eq (i : Ω) (x : Labels ((H i).all (I × Bool))) (j : I × Bool) :
      dual H (fun i => d i • (1 : Matrix I I ℤ)) i x j =
      @HMul.hMul (Word (H i)) (Word (H i)) (Word (H i)) _ (d i) (x j) := by
    change (I × Bool → Word (H i)) at x
    change (∑ l : I × Bool, ((dbl (d i • (1 : Matrix I I ℤ))ᵀ j l : ℤ) : Word (H i)) *
      x l) = _
    rcases j with ⟨r,b⟩
    rw [Fintype.sum_prod_type]
    simp only [dbl_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
    simp
  apply Scale.Near.pi (Y := fun (_ : I × Bool) i => Word (H i))
  intro j
  exact (he.comp_right (fun _ x => x j)).congr_right fun i x => (eq i x j).symm

variable [Arena.Facts]

lemma cancel_dual (tr : B.Trace k) (H : Ω → Region) {d : Ω → ℤ}
    (h : k.log.Sub (seqGerm B.U d)) (nz : seqGerm B.U d ≠ 0)
    {a b : Obj B (fun i => Labels ((H i).all (I × Bool)))}
    (m : Obj.Map (dual H (fun i => d i • (1 : Matrix I I ℤ))) a b)
    (fixed : Obj.Map (dual H (fun i => d i • (1 : Matrix I I ℤ))) a a ∨
             Obj.Map (dual H (fun i => d i • (1 : Matrix I I ℤ))) b b) :
    b ≤ a := by
  obtain ⟨e,he⟩ := near_dual (I := I) tr H h nz
  have q : B.QuasiAdditiveEquiv e := he.symm.quasi m.quasi
  have le := (Obj.le_relabel q).mpr (m.of_near he.symm)
  rcases fixed with ha | hb
  · exact le.trans_eq (Obj.eq_of_length_le ((Obj.le_relabel q).mpr (ha.of_near he.symm))
      (Obj.length_relabel q a).le).symm
  · exact (Obj.relabel_le_relabel q).mp
      ((Obj.eq_of_length_le ((Obj.le_relabel q).mpr (hb.of_near he.symm))
        (Obj.length_relabel q b).le).symm.trans_le le)

end AbsoluteHodge.Bridge.PP
