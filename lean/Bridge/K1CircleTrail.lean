module
public import Bridge.K1CircleDash
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProofs

/-! Exponential control in the Betti labeling. Each traversal follows
the ideal shear, with inverse permutation on the return traversal. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter Equiv Matrix ArithmeticLayout
open scoped Alphabet Matrix.Norms.L2Operator

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V} {ι : Type}

def beatMap (L : WindingLayout B a) (l : ι → ℕ) (v : ι) (d : ℕ) :
    Perm (L.X × L.Y) →* Perm (L.strip l v d) where
  toFun x := (L.repeatBoth l v x).prodCongr (Equiv.refl _)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

def ShortBeat (m : L.LoopData t e) {i : I} {p : a.Choice i} {u : t.Seat}
    (c : B.Cast p u) (l : ι → ℕ) (v : ι) (d : ℕ) (H : ℝ) : Prop :=
  ∀ (w : Sigma B.rank) (n : Fin (t.g.len (B.key w.1) w.2)),
    let s := (L.betti c).song m.kits t.normalize t.C l v d w
    ‖s.up n - 1‖ ≤ H * Real.exp (-(d : ℝ)) ∧ ‖s.down n - 1‖ ≤ H * Real.exp (-(d : ℝ))

lemma short_beats [Finite I] (m : L.LoopData t e) (ready : L.Ready m.kits t.normalize)
    (ad : a.AdmissibleStage t.m) (norm : t.normalize = true)
    (hr : t.rs < t.m.size) (cut : ShortCut t.C) :
    ∃ H : ℝ, 0 < H ∧ ∀ {i : I} {p : a.Choice i} {u : t.Seat} {c : B.Cast p u},
      OnCircle c → a.Acts p t.g → q u.z = t.g.c →
      ∀ {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ), ShortBeat m c l v d H := by
  obtain ⟨M,pos,dash⟩ := dash_budget t
  rw [norm] at ready
  choose C posC steps using fun j => cut ad hr pos (B.key j) L.bar (m.kits j) (ready j)
  obtain ⟨H,posH,hi⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr fun j => eventually_ge_atTop (C j))).exists
  refine ⟨H,posH,?_⟩
  intro i p u c hc act hz ι l v d
  rintro ⟨j,k⟩ n
  obtain ⟨⟨r,f⟩,⟨s,g⟩⟩ := dash hc act hz j k n
  have e := mul_le_mul_of_nonneg_right (hi j) (Real.exp_pos (-(d:ℝ))).le
  rw [norm]
  exact ⟨(steps j p u.2.1.le f (L.rep l v j) d).trans e,
    (steps j p u.2.1.le g (L.rep l v j) d).trans e⟩

lemma beat_trail (m : L.LoopData t e) {i : I} {p : a.Choice i} {u : t.Seat}
    {c : B.Cast p u} (hc : OnCircle c) {l : ι → ℕ} {v : ι} {d : ℕ}
    {H : ℝ} (pos : 0 < H) (short : ShortBeat m c l v d H)
    {N : ℕ} (len : ∀ w : Sigma B.rank, t.g.len (B.key w.1) w.2 ≤ N) (rev : Bool) :
    Trail (Jet.Click H d) (tourBound (Sigma B.rank) N) 1
      (beatMap L l v d (L.rack.sweep false (stop rev (t.matrices B))))
      ((L.betti c).loop m.kits t.normalize t.C l v d rev) := by
  let f := beatMap L l v d
  let ok := fun (A : Matrix (L.strip l v d) (L.strip l v d) ℂ) (π : Perm (L.X × L.Y)) =>
    ‖A - (f π).pmat ℂ‖ ≤ H * Real.exp (-(d : ℝ))
  let s := (L.betti c).song m.kits t.normalize t.C l v d
  have h := L.rack.sweepTrail (M := t.matrices B) false rev (t.g.L.schedule B) s len ok
    (fun w n => by
      unfold ok
      rw [map_one,pmat_one]
      exact (short w n).1)
    (fun w n => by
      unfold ok
      rw [map_one,pmat_one]
      exact (short w n).2)
    (fun w => by
      rcases w with ⟨j,k⟩
      change ‖(f (L.rack.hit false j rev k (fun i => (c.note j k i : DigitRing L.K.len)))).pmat ℂ -
        (f (L.rack.hit false j rev k ((t.matrices B j).col k))).pmat ℂ‖ ≤ _
      rw [hc.column,L.rack.hit_cast,sub_self,norm_zero]
      positivity)
  refine h.mapVertices f ?_
  intro x y A hA
  rw [Jet.Click,← map_inv,← map_mul]
  exact hA

end AbsoluteHodge.Bridge.K1

