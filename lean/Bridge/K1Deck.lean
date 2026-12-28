module
public import Bridge.K1Listen
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingRule

/-! Formal winding controls evaluation at every root over a fixed
point. The rotation exponent depends only on the embedding and the
two roots, so it is simultaneous for all labels and mode counts. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open VolumeComparison.Puiseux AnnularComparison Matrix Equiv
open scoped Alphabet

private lemma pick_rotation (σ : qbar →+* ℂ) {w w' : ℂ} (hw : w ≠ 0) {e : ℕ+}
    (h : w ^ e.val = w' ^ e.val) :
    ∃ n : ℕ, σ (tateRoot e) ^ n * w = w' := by
  have prim := (isPrimitiveRoot_tateRoot e.val).map_of_injective σ.injective
  have one : (w'/w) ^ e.val = 1 := by rw [div_pow,← h,div_self (pow_ne_zero _ hw)]
  obtain ⟨n,_,hn⟩ := prim.eq_pow_of_pow_eq_one one
  exact ⟨n,(eq_div_iff hw).mp hn⟩

private lemma eval_rotation {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : ℕ+} {n : ℕ} {w w' : ℂ} (s : ℂ) (σ : qbar →+* ℂ)
    (hw : σ (tateRoot e) ^ n * w = w')
    {g : Air Bool qbar Y} {u : Perm Y}
    (h : GeneralLinearGroup.map (HodgeBounds.tint e n) g =
      pm (Puiseux Bool qbar) u * g * (pm (Puiseux Bool qbar) u)⁻¹) :
    evalM σ (fuse s w') g.val =
      (pm ℂ u).val * evalM σ (fuse s w) g.val * (pm ℂ u)⁻¹.val := by
  have x : fuse s w' = fun j => σ (fuse 1 (windUnit e ^ n) j).val * fuse s w j := by
    funext j
    cases j
    · simpa [fuse,windUnit] using hw.symm
    · simp [fuse]
  rw [x,← evalM_twist]
  change evalM σ (fuse s w) (GeneralLinearGroup.map (HodgeBounds.tint e n) g).val = _
  rw [h,← map_inv,← map_inv,Units.val_mul,Units.val_mul,pm_val,pm_val,pm_val,pm_val,
    Equiv.pmat_mul,Equiv.pmat_mul,Equiv.mul_pmat,Equiv.mul_pmat]
  rfl

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} {k X : ℝ} {D M : ℕ} {fixed : FixedList}
    {R : CompositeHeights.Rates V} {st : CompositeHeights.Stock}
    {i : I} {p : a.Choice i} {j : J}

lemma deck_listen (line : Lineup k D l)
    (pay : Pay a (bandLimit k D) t.g.vertices q.e q.roster t.g.beats (a.watched t.g)
      t.rw R (M * X) st)
    (ledger : Ledger R t a k D M X fixed) (hp : a.TunedIn p t.g)
    (wind : (q.loopData j).Wind) (s w w' : ℂ)
    (h : t.Audible q.e s w) (hw : w ^ q.e.val = w' ^ q.e.val) :
    ∃ n : ℤ, ∀ (cold : Perm (l j).C) {ι : Type} (L : ι → ℕ) (v : ι) (d : ℕ),
      let P := pm ℂ ((l j).turn ((l j).winding cold ^ n) L v d)
      (q.loopData j).listen p s w' L v d = P * (q.loopData j).listen p s w L v d * P⁻¹ := by
  obtain ⟨n,hn⟩ := pick_rotation p.σ h.nz hw
  have aud : t.Audible q.e s w' := by
    refine ⟨h.small,?_,?_⟩
    · intro he
      exact pow_ne_zero q.e.val h.nz (hw.trans (by rw [he,zero_pow q.e.pos.ne']))
    · rw [← norm_pow,← hw,norm_pow]
      exact h.low
  refine ⟨n,?_⟩
  intro cold ι L v d
  dsimp only
  rw [zpow_natCast]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,
    ← (tone_listen (j := j) line pay ledger hp aud L v d).eval,
    ← (tone_listen (j := j) line pay ledger hp h L v d).eval]
  exact eval_rotation s p.σ hn (wind n cold L v d)

end AbsoluteHodge.Bridge.K1
