module
public import Bridge.K1FormalMatch
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ChangeProof

/-! The relabeling on all the other blocks and the cold labels
commutes with the active block. This gives the two-sided change of
frames for both Taylor steps and shears. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Matrix Equiv AnnularComparison
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {g : RouteSelection V}
    {R : Type} [CommRing R] {ι : Type}

def stripFrame (β : ∀ j, L.Gauge j) (c : Perm L.C)
    (l : ι → ℕ) (v : ι) (d : ℕ) : Perm (L.strip l v d) :=
  (L.repeatBoth l v (L.joint (L.relabelBy β c))).prodCongr (Equiv.refl _)

private lemma patch_block (β : ∀ j, L.Gauge j) (c : Perm L.C) (j : B.B)
    (l : ι → ℕ) (v : ι) :
    ∃ τ : Perm (L.Area l v), (∀ u, τ * L.rep l v j u = L.rep l v j u * τ) ∧
      ∀ u, L.rep l v j u * τ =
        L.repeatBoth l v (L.joint (L.relabelBy (Function.update β j (L.red j u)) c)) := by
  let x := L.relabelBy (Function.update β j 1) c
  let f := (L.repeatBoth l v).comp L.joint
  refine ⟨f x, ?_, ?_⟩
  · intro u
    let y := L.rack.permAt j (L.finger j (L.red j u))
    change f x * f y = f y * f x
    rw [← map_mul,← map_mul]
    apply congrArg f
    apply L.rack.perm_permAt
    simp
  · intro u
    let y := L.rack.permAt j (L.finger j (L.red j u))
    change f y * f x = f _
    rw [← map_mul]
    apply congrArg f
    unfold x y WindingLayout.relabelBy
    rw [ArithmeticLayout.permAt_eq, ← map_mul]
    apply congrArg
    apply Prod.ext
    · funext t
      by_cases h : t = j
      · subst t
        simp
      · simp [h]
    · simp

lemma shift_step {s s' : L.Score g R} {k : L.Kits} {vary : Bool}
    {β : ∀ j, L.Gauge j} (c : Perm L.C)
    (C : ℕ) (l : ι → ℕ) (v : ι) (d : ℕ)
    (ready : L.Ready k vary) (align : WindingLayout.Score.Match vary s s' β)
    (j : B.B) (i : B.rank j) (A : g.Node (B.key j) i → L.G j)
    (points : ∀ n, s'.point j i n = (L.F j).push (A n) (s.point j i n))
    (x y : g.Node (B.key j) i) :
    s'.step k vary C l v d j i x y *
        (stripFrame (L := L) (Function.update β j (L.red j (A x))) c l v d).pmat R =
      (stripFrame (L := L) (Function.update β j (L.red j (A y))) c l v d).pmat R *
        s.step k vary C l v d j i x y := by
  obtain ⟨τ,comm,patch⟩ := patch_block (L := L) β c j l v
  unfold WindingLayout.Score.step stripFrame
  rw [points,points,align.2.1, ← patch, ← patch, pmat_prodCongr, pmat_prodCongr, pmat_refl]
  exact Jet.Change.of_prerequisites.moves.pull (A x) (A y) τ comm
    (Jet.Ready.live (ready j) (align.1 j i x)) (Jet.Ready.live (ready j) (align.1 j i y))

lemma shift_pulse {s s' : L.Score g R} (β : ∀ j, L.Gauge j) (c : Perm L.C)
    (l : ι → ℕ) (v : ι) (d : ℕ) (j : B.B) (i : B.rank j) (rev : Bool)
    (S : L.Gauge j) (col : s'.col j i = S.val *ᵥ s.col j i) :
    s'.pulse l v d j i rev *
        (stripFrame (L := L) (Function.update β j S) c l v d).pmat R =
      (stripFrame (L := L) (Function.update β j S) c l v d).pmat R *
        s.pulse l v d j i rev := by
  let γ := Function.update β j S
  have hp : ∀ x, L.finger j (γ j) x = tip false (S⁻¹).val x := by
    intro x
    unfold γ WindingLayout.finger
    rw [Function.update_self]
    funext ⟨t,b⟩
    rw [DigitWindows.ccontra_apply]
    rfl
  have he := L.rack.perm_hit (fun t => L.finger t (γ t), c)
    false j rev i (s.col j i) (s'.col j i) S hp col
  let w := L.joint (L.relabelBy γ c)
  change w * s.hit j i rev = s'.hit j i rev * w at he
  have hm := congrArg (L.repeatBoth l v) he.symm
  rw [map_mul,map_mul] at hm
  unfold WindingLayout.Score.pulse
  rw [← pmat_mul_perm, ← pmat_mul_perm]
  exact congrArg (fun e : Perm (L.Area l v) => (e.prodCongr (Equiv.refl (Fin d))).pmat R) hm

end AbsoluteHodge.Bridge.K1

