module
public import Bridge.K1CircleClose
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceEstimates

/-! The short circle estimate with one common offset for the whole
packet. This discharges the remaining archimedean input to the
construction of the arithmetic gates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter Equiv AnnularComparison
open scoped Alphabet Matrix.Norms.L2Operator

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V} {ι : Type}

lemma circle_close {m : L.LoopData t e} (valid : m.Valid)
    (house : House t a) {H W : ℝ} (pos : 0 < H) (beats : BeatControl m H)
    {i : I} {p : a.Choice i} (D : L.Hears t p e) (tuned : a.TunedIn p t.g)
    (acts : a.Acts p t.g) (u : t.Seat) (hz : q u.z = t.g.c)
    (l : ι → ℕ) (v : ι) (d : ℕ)
    (bound : Real.log H - d ≤ W) :
    m.IsCloseToPermutation p u.s (u.root e) (L.beta t p u.s u.z) l v d W := by
  obtain ⟨c,hc⟩ := circle_cast acts B u hz
  have match' := betti_match L m D house tuned valid u c
  let g := L.turn (L.beta t p u.s u.z) l v d
  let A := m.listen p u.s (u.root e) l v d
  let Z := (L.betti c).play m.kits t.normalize t.C l v d
  have move : Z = pm ℂ g * A * (pm ℂ g)⁻¹ := by
    have eq := telescope L _ _ m.kits t.normalize _ 1 t.C l v d valid.ready match'
    have star : c.y = fun j => a.star p t.g u.s (B.key j) := funext hc.starts
    unfold A
    rw [(realization_estimate L m D (u.audible e)).2]
    rw [star] at eq
    exact eq
  have back : Z⁻¹ = pm ℂ g * A⁻¹ * (pm ℂ g)⁻¹ := by
    rw [move,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have h := beats hc acts hz l v d
  have cost : H * Real.exp (-(d:ℝ)) ≤ Real.exp W := by
    simpa only [sub_eq_add_neg,Real.exp_add,Real.exp_log pos] using Real.exp_le_exp.mpr bound
  constructor
  · rw [sharp_shear,transfer_error move]
    exact h.1.trans cost
  · rw [sharp_shear,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,transfer_error back]
    exact h.2.trans cost

variable [Finite I] {J : Type} [Finite J] {b : J → TestBlocks V}
    {l : ∀ j, WindingLayout (b j) a} {k X : ℝ} {D M : ℕ} {fixed : FixedList}

theorem near_circle {Q : ArithmeticGates t l} (acct : Accounts t a k D M X fixed)
    (line : Lineup k D l) (he : Q.e = bandRoot V k D) (valid : ∀ j, (Q.loopData j).Valid)
    (house : House t a) (norm : t.normalize = true)
    (hr : t.rs < t.m.size) (cut : ShortCut t.C) (hm : 0 < M) :
    NearAtCircle Q M := by
  choose H pos ctrl using fun j =>
    beat_control (Q.loopData j) (valid j) house.ha.toAdmissibleStage norm hr cut
  obtain ⟨W,hi⟩ := (eventually_all.mpr fun j => eventually_ge_atTop (Real.log (H j))).exists
  refine ⟨W,?_⟩
  intro j i p tuned acts s z hs hz ι l' v d
  have low : ‖q z‖ < t.rw := by
    rw [hz,Complex.norm_real, Real.norm_of_nonneg t.c_pos.le]
    exact t.c_lt.trans t.c'_rw
  let u : t.Seat := ⟨(s,z),hs,low⟩
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact circle_close (valid j) house (pos j) (ctrl j)
    (acct.hears he (line.band j) tuned) tuned acts u (hz.trans t.gc.symm) l' v d
      (sub_le_sub (hi j) (div_le_self (by positivity) hm'))

theorem hodge_gates (acct : Accounts t a k D M X fixed)
    (ha : a.Anchored t.m t.g.O) (hi : a.Interested t.g) (line : Lineup k D l)
    (norm : t.normalize = true) (hr : t.rs < t.m.size) (cut : ShortCut t.C)
    (hm : 0 < M) :
    ∃ Q : ArithmeticGates t l, Q.e = bandRoot V k D ∧
      Q.HodgeEstimate (windEncore t I) k D M X fixed := by
  obtain ⟨Q,he,ok,done⟩ := winding_gates acct ha.ar norm hi line
  have house : House t a := ⟨ha,fun h => by simp [norm] at h⟩
  exact ⟨Q,he,done (near_circle acct line he (fun j => (ok j).1) house norm hr cut hm)⟩

end AbsoluteHodge.Bridge.K1

