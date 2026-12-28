module
public import Bridge.ScreenPPDisk

/-! Compile a measurement at the center of a specializing disk to a shelf of
arithmetic diagrams. Matching any common prefix then preserves the measurement. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open scoped Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U}
    {J : Type} {I : J → Type} [∀ j, Finite (I j)] {R : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I R Γ}
    {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]

lemma disk_spec (tr : S.Trace k) {b : ∀ g, (L.C g).Obj X} (h : L.After X b) :
    ∃ (P : ∀ i, SampleProduct I (R i) (X i)) (d : ℕ),
      (∀ᶠ i in S.U, (P i).src.Fits d (k.height i)) ∧
      ∀ g : Γ, ∃ c > 0, ∃ Y : ∀ i, ℂ → L.arena g i (X i),
        SpecDisk S.U L.t.width k.height (L.radius g) c
          (fun i z θ => (P i).sample L.t.width (L.song g i z θ)) Y ∧
        Raw.Shows (B := L.B g) (fun i => (L.arena g i).shift (Y i 0) L.t.l) (b g).val := by
  obtain ⟨a,ha,realize⟩ := h
  obtain ⟨P,d,hd,hP⟩ := pre_sample tr ha
  refine ⟨P,d,hd,?_⟩
  intro g
  obtain ⟨c,hc,y,hol,cap,circ,cent⟩ := realize g
  have ho := cent (fun _ => 0) (Eventually.of_forall fun i => by
    rw [norm_zero]; exact (Real.exp_pos _).le)
  refine ⟨c,hc,fun i z => (L.arena g i).shift (y i z) (-L.t.l),?_,?_⟩
  · intro ε hε
    have one := uniform (U := S.U)
      (fun i (z : ℂ × ℝ) => ‖z.1‖ = Real.exp (-L.radius g i))
      (fun i (z : ℂ × ℝ) => dist ((L.arena g i).shift (y i z.1) (-L.t.l))
        ((P i).sample L.t.width (L.song g i z.1 z.2)) ≤ ε * Real.sqrt (Real.log (k.height i)))
      (by
        intro f hf
        let τ : L.Turn g := ⟨fun i => (f i).1,fun i => (f i).2,hf⟩
        have eq := close tr (circ τ) (hP ⟨g,τ⟩) hε
        apply eq.mono
        intro i hi
        rw [← (L.arena g i).dist_shift_shift _ _ L.t.l, Arena.shift_shift,
          neg_add_cancel, Arena.shift_zero]
        exact hi)
    have two := uniform (U := S.U) (fun i (z : ℂ) => ‖z‖ ≤ Real.exp (-c * k.height i))
      (fun i z => dist (y i z) (y i 0) ≤ ε * Real.sqrt (Real.log (k.height i)))
      (fun f hf => close tr (cent f hf) ho hε)
    filter_upwards [one,two] with i hi hj
    refine ⟨(hol i).map ((L.arena g i).wMap_shift _),?_,fun s e θ _ => hi (s,θ) e,?_⟩
    · intro s hs
      simpa only [Therm.width,sub_eq_add_neg,add_neg_cancel] using (cap i s hs).shift (-L.t.l)
    · intro s hs
      rw [Arena.dist_shift_shift]
      exact hj s hs
  · simp only [Arena.shift_shift, neg_add_cancel, Arena.shift_zero]
    exact ho

omit [∀ j, Finite (I j)] in
lemma checks_size {Y : ℕ → Type} [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
    (tr : S.Trace k) (P : ∀ i, Pattern (X i) (Y i))
    (g g' : Γ) (b : ∀ g, (L.C g).Obj X)
    {y : ∀ i, L.arena g i (X i)} {y' : ∀ i, L.arena g' i (X i)}
    (h : Raw.Shows (B := L.B g) (fun i => (L.arena g i).shift (y i) L.t.l) (b g).val)
    (h' : Raw.Shows (B := L.B g') (fun i => (L.arena g' i).shift (y' i) L.t.l) (b g').val)
    (lim : Tendsto (fun i => (L.arena g i).length ((P i).eval (y i)) / Real.log (k.height i)
      - (L.arena g' i).length ((P i).eval (y' i)) / Real.log (k.height i)) S.U (𝓝 0)) :
    (L.C g).size (Pattern.lift (L.C g) P (b g)) =
    (L.C g').size (Pattern.lift (L.C g') P (b g')) := by
  have pull {w : Γ} {z : ∀ i, L.arena w i (X i)}
      (e : Raw.Shows (B := L.B w) (fun i => (L.arena w i).shift (z i) L.t.l) (b w).val) :
      S.eval (fun i => (L.arena w i).length ((P i).eval (z i)) + L.t.l * width (Y i)) =
      (Pattern.lift (L.C w) P (b w)).val.length := by
    have t := ((e.gradeK (fun i => (P i).good_left)).gradeQ (fun i => (P i).good_right)).length_eq
    simp only [Raw.length,Raw.gradeK,Raw.gradeQ,Arena.gradeK_shift,Arena.gradeQ_shift,Arena.length_shift] at t
    exact t
  have u := pull h
  have v := pull h'
  have eq : (Pattern.lift (L.C g) P (b g)).val.length = (Pattern.lift (L.C g') P (b g')).val.length := by
    rw [← u, ← v, ← sub_eq_zero, ← S.eval_sub, S.eval_eq_zero_iff]
    simp only [tr.weight, inv_mul_eq_div, add_sub_add_right_eq_sub, sub_div]
    exact lim
  change Obj.size L.t.l L.t.u _ = Obj.size L.t.l L.t.u _
  unfold Obj.size
  rw [eq]

omit [Digit] [Arena.Facts] in
theorem translation : ExpressionTranslation where
  compile := by
    intro _ _ S k tr J I _ R Γ L X _ _ _ b hb f α valid e he
    obtain ⟨T,Y,b',hb',P,hP⟩ := hb
    obtain ⟨z,d,hd,hz⟩ := disk_spec tr (after_pi tr hb')
    let row (n i : ℕ) : Diagram I (R i) := {
      β := e n
      Y := ∀ j, Y j i
      plate := z i
      Out := X i
      measure := P i }
    let shelf : Shelf I R := ⟨{f with N := d}, row⟩
    refine ⟨shelf,rfl,⟨⟨valid.pos,valid.lo,valid.sane,valid.hi,valid.gap⟩,
      fun n => hd.mono fun _ hi => ⟨he n,hi⟩⟩,?_⟩
    intro g g' bound ix hix hg hg' hs
    obtain ⟨c,hc,y,dy,hy⟩ := hz g
    obtain ⟨c',hc',y',dy',hy'⟩ := hz g'
    have eq (v : Γ) (hv : L.β v = e ∘ ix) :
        L.radius v = (fun i => k.height i ^ (row (ix i) i).β) := by
      funext i
      rw [Lineup.radius,hv]
      rfl
    rw [eq g hg] at dy
    rw [eq g' hg'] at dy'
    have lim := hs (fun i => row (ix i) i) (hix.mono fun i hi => ⟨_,hi,rfl⟩) hc hc' y y'
      dy dy'
    change (L.C g).size (b g) = (L.C g').size (b g')
    rw [hP g, hP g']
    exact checks_size tr P g g' (fun w => (L.C w).packPi fun j => b' j w) hy hy' lim

end AbsoluteHodge.Bridge.PP
