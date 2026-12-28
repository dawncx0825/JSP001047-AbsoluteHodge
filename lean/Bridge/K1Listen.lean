module
public import Bridge.K1Cash
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-! Absolute convergence gives a genuine invertible matrix over the
values, with determinant one. The unspecified value in the definition
of the listening function therefore drops out. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open VolumeComparison.Puiseux Real
open scoped Alphabet Matrix.Norms.L2Operator

private lemma evaluated_det {Y : Type} [Fintype Y] [DecidableEq Y]
    {σ : qbar →+* ℂ} {x : Bool → ℂ} {g : Air Bool qbar Y}
    (ha : AbsoluteM σ x g.val) (hdet : g.val.det = 1) : (evalM σ x g.val).det = 1 := by
  let M : Matrix Y Y (absoluteRing σ x) := Matrix.of fun i j => ⟨g.val i j,ha i j⟩
  have hd : M.det = 1 := by
    apply Subtype.ext
    change (absoluteRing σ x).subtype M.det = (absoluteRing σ x).subtype 1
    rw [map_one,RingHom.map_det]
    exact hdet
  change ((evalRingHom σ x).mapMatrix M).det = 1
  rw [← RingHom.map_det,hd,map_one]

private lemma silent_eval {f : Puiseux Bool qbar} (h : Silent true f)
    (σ : qbar →+* ℂ) (s w : ℂ) : eval σ (fuse s w) f = eval σ (fuse 0 w) f := by
  apply tsum_congr
  intro i
  by_cases hi : f.coeff i = 0
  · simp [VolumeComparison.Puiseux.term,hi]
  have h0 := h i hi
  unfold VolumeComparison.Puiseux.term VolumeComparison.Puiseux.mon
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases j <;> simp [fuse,h0]

variable [Digit] {V : Chapel} {I ι : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} {k X : ℝ} {D M : ℕ} {fixed : FixedList}
    {R : CompositeHeights.Rates V} {st : CompositeHeights.Stock}
    {i : I} {p : a.Choice i} {j : J} {s w : ℂ}
    {b' : TestBlocks V} {L' : WindingLayout b' a} {e : ℕ+}

private lemma evaluated (m : L'.LoopData t e) (L : ι → ℕ) (v : ι) (d : ℕ)
    (ha : AbsoluteM p.σ (fuse s w) (m.u L v d).val)
    (hb : AbsoluteM p.σ (fuse s w) (m.u L v d)⁻¹.val) :
    evalM p.σ (fuse s w) (m.u L v d).val = (m.listen p s w L v d).val ∧
    evalM p.σ (fuse s w) (m.u L v d)⁻¹.val = (m.listen p s w L v d)⁻¹.val := by
  let f := evalM p.σ (fuse s w) (m.u L v d).val
  let g := evalM p.σ (fuse s w) (m.u L v d)⁻¹.val
  have u : f * g = 1 := by
    unfold f g
    rw [← evalM_mul ha hb,Units.mul_inv,evalM_one]
  have v' : g * f = 1 := by
    unfold f g
    rw [← evalM_mul hb ha,Units.inv_mul,evalM_one]
  have eq : (m.listen p s w L v d).val = f :=
    Classical.epsilon_spec (p := fun h : (Matrix _ _ ℂ)ˣ => h.val = f) ⟨⟨f,g,u,v'⟩,rfl⟩
  refine ⟨eq.symm,?_⟩
  have eq' : m.listen p s w L v d = ⟨f,g,u,v'⟩ := Units.ext eq
  rw [eq']
  rfl

variable (line : Lineup k D l)
    (pay : Pay a (bandLimit k D) t.g.vertices q.e q.roster t.g.beats (a.watched t.g)
      t.rw R (M * X) st)

include line pay in
lemma static_listen (h : V.sheet = none) (p : a.Choice i) (s w : ℂ) (L : ι → ℕ) (v : ι) (d : ℕ) :
    (q.loopData j).listen p s w L v d = (q.loopData j).listen p 0 w L v d := by
  have hm : evalM p.σ (fuse s w) ((q.loopData j).u L v d).val =
      evalM p.σ (fuse 0 w) ((q.loopData j).u L v d).val := by
    ext x y
    exact silent_eval (pay.still h (q.splice_steps j (line.key j) L v d).1 x y) _ _ _
  unfold WindingLayout.LoopData.listen
  rw [hm]

variable (ledger : Ledger R t a k D M X fixed) (hp : a.TunedIn p t.g)

include ledger line pay hp in
lemma tone_listen (aud : t.Audible q.e s w) (L : ι → ℕ) (v : ι) (d : ℕ) :
    (q.loopData j).Tone p s w L v d ((M * (d : ℝ) + st.H) * (1 - log (‖w‖ ^ q.e.val))) := by
  have bloom := pay.bloom (σ := p.σ) ⟨i,p,hp,rfl⟩ (aud.small.trans_le ledger.radius) aud.nz aud.low
  have sp := q.splice_steps j (line.key j) L v d
  obtain ⟨ha,_,fa⟩ := bloom.gate sp.1
  obtain ⟨hb,_,fb⟩ := bloom.gate sp.2
  obtain ⟨ea,eb⟩ := evaluated (p := p) (s := s) (w := w) (q.loopData j) L v d ha hb
  have le : (R.H * (((1+t.C)*d : ℕ) : ℝ) + st.H) * (1 - log (‖w‖ ^ q.e.val)) ≤
      (M * (d : ℝ) + st.H) * (1 - log (‖w‖ ^ q.e.val)) := by
    have hlog := log_nonpos (by positivity) (aud.low.le.trans ledger.rw)
    refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (by linarith)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ledger.arch (Nat.cast_nonneg _)
  refine ⟨ha,hb,ea,eb,?_,?_,?_⟩
  · rw [← ea]
    exact evaluated_det (g := (q.loopData j).u L v d) ha (det_double ..)
  · rw [← ea]
    rw [opNorm_none] at fa
    exact le_exp_of_log_le ((le_max_right _ _).trans (fa.trans le))
  · rw [← eb]
    rw [opNorm_none] at fb
    exact le_exp_of_log_le ((le_max_right _ _).trans (fb.trans le))

include ledger line pay hp in
lemma hol_listen (aud : t.Audible q.e s w) (L : ι → ℕ) (v : ι) (d : ℕ) (x y) :
    DifferentiableAt ℂ (fun z : ℂ × ℂ => ((q.loopData j).listen p z.1 z.2 L v d).val x y) (s,w) := by
  have bloom := pay.bloom (σ := p.σ) ⟨i,p,hp,rfl⟩ (aud.small.trans_le ledger.radius) aud.nz aud.low
  have f := (bloom.gate (q.splice_steps j (line.key j) L v d).1).2.1 x y
  apply (f.comp (s,w) (differentiable_fuse _)).congr_of_eventuallyEq
  filter_upwards [aud.nhds] with z hz
  exact congrArg (fun A => A x y)
    (tone_listen (j := j) line pay ledger hp hz L v d).eval.symm

end AbsoluteHodge.Bridge.K1
