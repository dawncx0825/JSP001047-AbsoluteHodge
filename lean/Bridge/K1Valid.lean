module
public import Bridge.K1Pinned
public import Bridge.K1Abacus
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-! Realization of prescribed sectors by actual pointed arithmetic gates.
The high-level frame is chosen on the specified branch. The auxiliary
columns are written over the algebraic field using a tuned embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux PuiseuxBounds
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {j : B.B} {t : Tent V}
    {k X : ℝ} {D M : ℕ} {fixed : FixedList}

private lemma fixed_column {i : I} {p : a.Choice i} (ar : a.Arithmetic)
    (hear : L.Hears t p e) (h : t.g.Has (B.key j) (some (B.f j).C.aux))
    (r : L.InitialConstraint e j (some (B.f j).C.aux)) :
    ∃ col, L.Written t.g j r col := by
  let w := q (t.eye.z/e.val)
  have ha : t.Audible e 0 w := by
    refine ⟨by simpa using t.rs_pos,q_ne _,?_⟩
    unfold w
    rw [← norm_pow,q_div_pow,t.eye.spec,Complex.norm_of_nonneg t.c_pos.le]
    exact t.c_lt.trans t.c'_rw
  have safe := hear.safe r h ha
  obtain ⟨y,yb,yw,ev⟩ := safe.at_origin rfl
  have coeff (f : L.F j) : (r.π f).coeff 0 = y f := by
    apply p.σ.injective
    exact (r.mute_edge rfl f).eval_zero.symm.trans (DFunLike.congr_fun (ev _ _ safe) f)
  let x := y.comp (L.drop j).ψ.toRingHom
  have lies : (B.f j).Lies x a.b (a.b (B.f j).C.aux) := by
    constructor
    · intro z
      exact (congrArg y ((L.drop j).ψ.commutes (algebraMap V.A (B.f j).C.B z))).trans (yb z)
    · exact (congrArg y ((L.drop j).ψ.commutes (B.f j).C.w)).trans yw
  obtain ⟨v,hv⟩ := ar.notes (B.key j)
  exact ⟨fun i => v L.K.len x ((t.g.L.chord (B.key j)).name i),x,lies,
    fun f => coeff ((L.drop j).ψ f),v,hv,fun _ => rfl⟩

private lemma starts_pinned (acct : Accounts t a k D M X fixed)
    (he : e = bandRoot V k D) (hl : (L.K.len : ℝ) ≤ D * Real.log k) (j : B.B) :
    ∃ r : ∀ x, t.g.Has (B.key j) x → L.InitialConstraint e j x,
      L.Pinned (r none (t.g.has_start _)) := by
  obtain ⟨⟨r⟩,hr⟩ := acct.startsAt he hl j (t.g.has_start _)
  obtain ⟨z,hz⟩ := pin_frame r (hr r)
  refine ⟨fun x => ?_,?_⟩
  · cases x with
    | none => exact fun _ => z
    | some x => exact fun hx => Classical.choice (acct.startsAt he hl j hx).1
  · exact hz

theorem valid_data (acct : Accounts t a k D M X fixed) (ar : a.Arithmetic)
    (norm : t.normalize = true) (hi : a.Interested t.g)
    (he : e = bandRoot V k D) (hl : (L.K.len : ℝ) ≤ D * Real.log k) :
    ∃ m : L.LoopData t e, m.Valid ∧ m.Pinned := by
  classical
  obtain ⟨i,p,hp⟩ := hi
  choose r pinned using starts_pinned acct he hl
  have hear := acct.hears he hl hp
  have notes (j : B.B) : ∃ col, ∀ h,
      L.Written t.g j (r j (some (B.f j).C.aux) h) col := by
    by_cases ok : t.g.Has (B.key j) (some (B.f j).C.aux)
    · obtain ⟨c,hc⟩ := fixed_column ar hear ok (r j _ ok)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨fun _ _ => 0,fun h => (ok h).elim⟩
  choose col written using notes
  have kits (j : B.B) := Jet.DiagonalFrame.of_prerequisites.exists_kit (B.f j).C (L.F j)
  choose kit _ ready using kits
  refine ⟨⟨kit,r,col⟩,⟨?_,written,?_⟩,pinned⟩
  · rw [norm]
    exact fun j => ready j a.b
  · intro i p _ z _ j
    exact arrives_frame (pinned j) p z

theorem valid_gates {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    (acct : Accounts t a k D M X fixed) (ar : a.Arithmetic)
    (norm : t.normalize = true) (hi : a.Interested t.g) (line : Lineup k D l) :
    ∃ q : ArithmeticGates t l, q.e = bandRoot V k D ∧
      ∀ j, (q.loopData j).Valid ∧ (q.loopData j).Pinned := by
  choose data ok using fun j => valid_data acct ar norm hi rfl (line.band j)
  exact ⟨⟨_,data⟩,rfl,ok⟩

end AbsoluteHodge.Bridge.K1
