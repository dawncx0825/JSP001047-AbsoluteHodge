module
public import Bridge.K1GongRender
public import Bridge.K1CircleCast
public import Bridge.K1Diagonal

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux AnnularComparison ModeEstimates DiagramBounds
open scoped Alphabet
set_option maxHeartbeats 1600000

lemma log_root {w : ℂ} (hw : w ≠ 0) (e : ℕ+) :
    ∃ z : ℂ, q (z / (e.val : ℂ)) = w := by
  let a : ℂ := 2 * Real.pi * Complex.I
  have ha : a ≠ 0 := by unfold a; exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (e.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.ne_zero
  refine ⟨(Complex.log w / a) * e.val, ?_⟩
  rw [mul_div_cancel_right₀ _ he]
  change Complex.exp (a * (Complex.log w / a)) = w
  rw [mul_div_cancel₀ _ ha,Complex.exp_log hw]

lemma phase_angle (b : PairedAnnuli) :
    ∃ angle : Circle → ℝ, ∀ x, q (sectorW b.S (angle x) / (b.e.val : ℂ)) = b.phase x := by
  have lift (x : Circle) : ∃ θ : ℝ, q (sectorW b.S θ / (b.e.val : ℂ)) = b.phase x := by
    obtain ⟨z,hz⟩ := log_root (norm_ne_zero_iff.mp ((b.norm_phase x).trans_ne b.low_pos.ne')) b.e
    have h : ‖q z‖ = Real.exp (-b.S) := by
      rw [← q_div_pow z b.e,hz,norm_pow,b.norm_phase,b.low_pow]
    exact ⟨_,(sectorW_eq h).symm ▸ hz⟩
  exact Classical.axiomOfChoice lift

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {t : Tent V}

lemma perch_cast (acts : a.Acts p t.g) (stage : a.AdmissibleStage t.m) (B : TestBlocks V)
    (u : t.Seat) :
    ∃ c : B.Cast p u, ∀ j, c.y j = a.perch p (B.key j) u.s (q u.z) := by
  classical
  let y := fun j => a.perch p (B.key j) u.s (q u.z)
  have src (j) : a.At p (B.key j) u.s (q u.z) (y j) :=
    a.at_perch (stage.exists_at p (B.key j) u.s (q u.z) u.ms u.mw (q_ne _))
  choose r hr using fun j k => (acts.plays u.s u.gs (B.key j)).2 k
  let node := fun (j : B.B) (k : B.rank j) (n : t.g.Node (B.key j) k) =>
    if (t.g.L.stem (B.key j) k).stop n = .start then y j else (r j k).node n
  have at_node (j k n) : (B.f j).P.co (node j k n) =
      (a.place p u.s,a.node p t.g u.s (q u.z) (B.key j) k n) := by
    unfold node
    split
    · rename_i h
      rw [a.node_start _ _ _ _ _ _ _ h]
      exact src j
    · rename_i h
      have atstar := acts.at_star u.s u.gs (B.key j)
      have hb : (B.f j).P.base (a.star p t.g u.s (B.key j)) = a.place p u.s := congrArg Prod.fst atstar
      have hw : (B.f j).P.z (a.star p t.g u.s (B.key j)) = a.arg p (B.key j) t.g.c := congrArg Prod.snd atstar
      apply Prod.ext
      · exact ((r j k).over n).trans hb
      · refine ((r j k).coord n).trans ?_
        rw [hb,hw]
        exact t.g.L.node_swap _ _ _ _ _ _ _ h
  refine ⟨⟨y,src,node,at_node,?_⟩,fun _ => rfl⟩
  intro j k
  simp only [node,Stem.start,↓reduceIte]

#print axioms phase_angle
#print axioms perch_cast
end AbsoluteHodge.Bridge.K1
