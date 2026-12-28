module
public import Bridge.SeedChart

/-! Simultaneous descent. Adapted from OpenAI/math Geo/Limit/SNC.lean,
sn_of_lift and sn_spread, retaining the same immersion for both tests. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000

variable {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {B U : ∀ i : Scope c, SFT (S.obj i.idx)}
    {u : Unif S U} {b : Unif S B}
    {j : ∀ i, U i ⟶ B i}
    {α : Type} [LinearOrder α] [Finite α] {m : ℕ}

def Framed {T : Scheme.{0}} (V : SFT T) (d : ℕ) : Prop :=
  ∃ P : SnPair T, P.U = V ∧ FullChart P.j ∧ ∀ x, P.bar.π.rdim x = d

lemma framed_of_lift (hj : u.Hom b j)
    {D : ∀ i, α → (B i).X.IdealSheafData}
    (hd : ∀ l, b.tower.IdealSeq (fun i => D i l))
    (hs : (B ⊤).π.SNC (D ⊤)) (hp : IsProjective (B ⊤).π)
    (ho : IsOpenImmersion (j ⊤).hom)
    (hr : ∀ x, x ∈ Set.range (j ⊤).hom ↔ ∀ l, x ∉ (D ⊤ l).support)
    (he : FullChart (j ⊤)) (dm : ∀ x, (B ⊤).π.rdim x = m) :
    ∀ᶠ i in stages (Scope c), Framed (U i) m := by
  have lr := hj.cartesian.logic_range (fun i =>
    (Unif.hom_fp i (j i) u).toLocallyOfFinitePresentation)
  filter_upwards [
    (lr.iff (Logic.all (fun l => (hd l).logic_support.not))).eventually hr,
    b.spread @IsProjective hp, hj.spread @IsOpenImmersion ho,
    b.cartesian.spread_snc b.lfp (D := D) hd hs,
    spread_chart hj he, uniform_dim b m hs.smooth dm] with i hri hpi hoi hsi hc hdim
  exact ⟨{ bar := B i, Label := α, D := D i, snc := hsi, U := U i, j := j i, range := hri },
    rfl,hc,hdim⟩

lemma framed_spread (v : Unif S U) (w : Unif S B)
    {D : α → (B ⊤).X.IdealSheafData} {k : U ⊤ ⟶ B ⊤}
    (hs : (B ⊤).π.SNC D) (hp : IsProjective (B ⊤).π)
    (ho : IsOpenImmersion k.hom)
    (hr : ∀ x, x ∈ Set.range k.hom ↔ ∀ l, x ∉ (D l).support)
    (he : FullChart k) (dm : ∀ x, (B ⊤).π.rdim x = m) :
    ∀ᶠ i in stages (Scope c), Framed (U i) m := by
  obtain ⟨q, h, ⟨j', hj⟩, hh⟩ := ((v.spread_hom w k).and
    (From.all (fun l => lift_ideal (X := w.tower) (hs.fg l)))).exists
  unfold Lifts at hh
  choose E hE using hh
  exact (Scope.eventually_iff_up h).mpr (framed_of_lift hj
    (D := fun i l => (E l).val i) hE hs hp ho hr he dm)

theorem Framed.eventual (v : Unif S U) (h : Framed (U ⊤) m) :
    ∀ᶠ i in stages (Scope c), Framed (U i) m := by
  obtain ⟨@⟨X, L, inst, D, hs, hp, A, k, ho, hr⟩, e, he, dm⟩ := h
  change A = U ⊤ at e
  subst A
  have := hs.finite
  have := hs.smooth
  obtain ⟨q, h, B', ⟨w⟩⟩ := (spread_obj_from S X (.mk) c).exists
  exact (Scope.eventually_iff_up h).mpr
    (framed_spread (v.res h) w (D := D) (k := k) hs hp ho hr he dm)

#print axioms Framed.eventual
end AbsoluteHodge.Bridge.Affine
