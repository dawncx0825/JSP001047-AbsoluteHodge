module
public import Bridge.ScreenPPFramed

/-! Simultaneous arithmetic selection for a countable family of shelves.
A finite set of constraints can be bought at each index. Its cardinal
may grow arbitrarily slowly along the given filter. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open Filter

universe v
variable {ι : Type} {C : ι → Type v} {l : Filter ι}

structure Purchase (C : ι → Type v) where
  can (i : ι) : ℝ → (C i → Prop) → Prop
  mono {i : ι} {r : ℝ} {P Q : C i → Prop} : can i r P → (∀ c, P c → Q c) → can i r Q
  weaken {i : ι} {s r : ℝ} {P : C i → Prop} : can i s P → s ≤ r → can i r P
  combine {i : ι} {r : ℝ} {X : Type} [Fintype X] {P : X → C i → Prop} :
    (∀ x, can i r (P x)) → can i (Fintype.card X * r) (fun c => ∀ x, P x c)
  limit : ℝ
  pos : 0 < limit
  redeem {i : ι} {r : ℝ} {P : C i → Prop} :
    can i r P → r ≤ limit → ∃ c, P c
  start (i : ι) : Nonempty (C i)

variable (b : Purchase C)

theorem simultaneous {D : Type} [Countable D] {h : ι → ℕ}
    (hh : Tendsto h l atTop) (R : D → ∀ i, C i → Prop)
    (hc : ∀ T : Finset D, ∀ᶠ i in l, ∃ c, ∀ d ∈ T, R d i c)
    (start : ∀ i, Nonempty (C i)) :
    ∃ c : ∀ i, C i, ∀ d, ∀ᶠ i in l, R d i (c i) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat D
  let P (i : ι) (n : ℕ) := ∃ c, ∀ d, e d < n → R d i c
  let p i := Nat.findGreatest (P i) (h i)
  have hp : Tendsto p l atTop := by
    refine tendsto_atTop.2 fun n => ?_
    have fin : Set.Finite {d | e d < n} := (Set.finite_Iio n).preimage he.injOn
    filter_upwards [hh.eventually (eventually_ge_atTop n),hc fin.toFinset] with i hi hx
    refine Nat.le_findGreatest hi ?_
    obtain ⟨c,hc⟩ := hx
    exact ⟨c,fun d hd => hc d (fin.mem_toFinset.mpr hd)⟩
  have spec (i) : P i (p i) :=
    Nat.findGreatest_spec (P := P i) (Nat.zero_le _) ⟨(start i).some,fun _ hd => by omega⟩
  choose c hc using spec
  exact ⟨c,fun d => (hp.eventually (eventually_gt_atTop (e d))).mono fun i hi => hc i d hi⟩

theorem choose_countable {D : Type} [Countable D] {h : ι → ℕ}
    (hh : Tendsto h l atTop) (R : D → ∀ i, C i → Prop)
    (cheap : ∀ d, ∀ r : ℝ, 0 < r → ∀ᶠ i in l, b.can i r (R d i)) :
    ∃ c : ∀ i, C i, ∀ d, ∀ᶠ i in l, R d i (c i) := by
  classical
  refine simultaneous hh R (fun T => ?_) b.start
  let r := b.limit / (Fintype.card T + 1 : ℝ)
  have hr : 0 < r := div_pos b.pos (by positivity)
  have good : ∀ᶠ i in l, ∀ d : T, b.can i r (R d.val i) :=
    eventually_all.mpr fun d => cheap d.val r hr
  filter_upwards [good] with i hi
  have le : (Fintype.card T : ℝ) * r ≤ b.limit := by
    calc
      _ ≤ (Fintype.card T + 1 : ℝ) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = b.limit := mul_div_cancel₀ _ (by positivity)
  obtain ⟨c,hc⟩ := b.redeem (b.combine (P := fun d : T => R d.val i) hi) le
  exact ⟨c,fun d hd => hc ⟨d,hd⟩⟩

end AbsoluteHodge.Bridge.K1
