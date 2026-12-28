module
public import Bridge.K1Hearing
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-! Naturality of the loop matrices, including the ordered product and
the doubling construction, under an arbitrary change of coefficients. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Matrix Equiv
open scoped Alphabet

private lemma change_play {M N : Type} [Monoid M] [Monoid N] {n : ℕ}
    (f : M →* N) (s : EvaluationDiagram M n) (s' : EvaluationDiagram N n)
    (up : ∀ i, f (s.up i) = s'.up i) (dn : ∀ i, f (s.down i) = s'.down i)
    (hit : ∀ r, f (s.hit r) = s'.hit r) (r : Bool) :
    f (s.play r) = s'.play r := by
  apply s.play_induct r (fun i x => f x = s'.part r i)
  · rw [hit,s'.part_last]
  · intro i x ih
    rw [map_mul,map_mul,dn,up,ih,s'.part_castSucc]

variable {R S : Type} [CommRing R] [CommRing S]

private lemma change_double {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (φ : R →+* S) (A B : Matrix (X × Y) (X × Y) R) :
    GeneralLinearGroup.map φ (double A B) = double (A.map φ) (B.map φ) := by
  apply Units.ext
  change (double A B).val.map φ = _
  rw [double_eq,double_eq]
  have hs (A B C D : Matrix (X × Y) (X × Y) R) :
      (stack A B C D).map φ = stack (A.map φ) (B.map φ) (C.map φ) (D.map φ) := by
    ext ⟨x,(_|_),y⟩ ⟨x',(_|_),y'⟩ <;> rfl
  rw [hs]
  let f : Matrix (X × Y) (X × Y) R →+* Matrix (X × Y) (X × Y) S := φ.mapMatrix
  change stack (f (A + A - A * B * A)) (f (A * B - 1)) (f (1 - B * A)) (f B) = _
  rw [map_sub,map_sub,map_sub,map_add,map_mul,map_mul,map_mul,map_one]
  rfl

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a}

private lemma change_loop {g : RouteSelection V} (s : L.Score g R) (φ : R →+* S)
    (k : L.Kits) (vary : Bool) (C : ℕ) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (r : Bool) :
    (s.loop k vary C l v d r).map φ = (s.transmit φ).loop k vary C l v d r := by
  let f : Matrix (L.strip l v d) (L.strip l v d) R →* Matrix (L.strip l v d) (L.strip l v d) S :=
    φ.mapMatrix.toMonoidHom
  change f (tune _ _ _) = tune _ _ _
  unfold tune
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  apply change_play
  · exact fun _ => Jet.step_map ..
  · exact fun _ => Jet.step_map ..
  · intro rev
    exact Equiv.pmat_map _ φ

theorem mark_transport (L : WindingLayout B a) : L.MarkTransport := by
  intro g R S _ _ s φ k vary C ι l v d
  unfold WindingLayout.Score.play
  rw [change_double,change_loop,change_loop]

lemma wind_of_match (tele : L.Telescope) (formal : L.FormalMatch)
    {t : Tent V} {e : ℕ+} {m : L.LoopData t e} (norm : t.normalize = true)
    (ready : L.Ready m.kits t.normalize) (pinned : m.Pinned) : m.Wind :=
  data_wind (mark_transport _) tele formal norm ready pinned

open VolumeComparison Puiseux

theorem realization_estimate (L : WindingLayout B a) : L.RealizationEstimate := by
  intro t i p e m D s w h
  let A := absoluteRing p.σ (fuse s w)
  let σ : qbar →+* A := HahnSeries.C.codRestrict A absolute_C
  let z : L.Score t.g A := {
    σ := σ
    point j k n := (m.rig.score.point j k n).codRestrict A
      (D.safe (m.rig.startsAt j _ (t.g.has_node _ k n)) (t.g.has_node _ k n) h)
    col := m.rig.col
  }
  have incl : z.transmit A.subtype = m.rig.score := rfl
  have val : z.transmit (evalRingHom p.σ (fuse s w)) = D.performance m.rig h := by
    have eq : (evalRingHom p.σ (fuse s w)).comp σ = p.σ := RingHom.ext fun x => eval_C _
    unfold WindingLayout.Score.transmit
    dsimp only [z]
    rw [eq]
    rfl
  refine ⟨⟨z,incl,val⟩,?_⟩
  intro ι l v d
  let Z := z.play m.kits t.normalize t.C l v d
  let Y := (D.performance m.rig h).play m.kits t.normalize t.C l v d
  have ar : GeneralLinearGroup.map A.subtype Z = m.u l v d := by
    unfold Z WindingLayout.LoopData.u
    rw [mark_transport L,incl]
  have cv : GeneralLinearGroup.map (evalRingHom p.σ (fuse s w)) Z = Y := by
    unfold Z Y
    rw [mark_transport L,val]
  have eq : Y.val = evalM p.σ (fuse s w) (m.u l v d).val := by
    rw [← ar,← cv]
    rfl
  apply Units.ext
  have listen : (m.listen p s w l v d).val = evalM p.σ (fuse s w) (m.u l v d).val :=
    Classical.epsilon_spec (p := fun g : (Matrix _ _ ℂ)ˣ =>
      g.val = evalM p.σ (fuse s w) (m.u l v d).val) ⟨Y,eq⟩
  exact listen.trans eq.symm

end AbsoluteHodge.Bridge.K1
