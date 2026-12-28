module
public import Bridge.SeedSlip
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-! Escape from bounded coordinate neighborhoods. The automorphism acts
on one complex point. Its continuity is never used. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι}

def markCoord (a : W.A) (p : W.Mark) : ℂ := W.loc p a

theorem continuous_markCoord (a : W.A) : Continuous (markCoord (W := W) a) :=
  (Sol.continuous_apply a).comp W.loc.continuous

theorem shift_mark (a : W.A) (p : W.Mark)
    (hx : Transcendental ℚ (markCoord a p)) (N : ℕ) :
    ∃ y : W.Mark, markCoord a y = markCoord a p + N := by
  have ht : Transcendental W.E (markCoord a p) :=
    fun h => hx (IsAlgebraic.restrictScalars ℚ h)
  have ht' : Transcendental W.E (markCoord a p + N) := by
    intro h
    exact ht (by simpa using h.sub (isAlgebraic_natCast (R := W.E) (A := ℂ) N))
  obtain ⟨f,hf⟩ := Fields.exists_auto_transcendental ht ht'
  let u : W.Pt := Sol.equivAlgHom.symm (f.toAlgHom.comp (Sol.equivAlgHom (W.loc p)))
  obtain ⟨y,hy⟩ := W.mark_properties.2.1 u
  refine ⟨y,?_⟩
  unfold markCoord
  rw [hy]
  exact hf

theorem couple_shift (c : Couple W g idx) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) (N : ℕ) :
    ∃ y : c.Z.Mark, markCoord (g (idx j)) (c.pass.lift y) = W.a (g (idx j)) + N := by
  let z := c.link.fine.center
  let p := c.link.fine.mark z
  let a := c.pass.ψ (g (idx j))
  have he : markCoord a p = W.a (g (idx j)) :=
    congrFun ((c.fine_on z (Metric.mem_ball_self c.link.fine.pos)).trans c.center) j
  obtain ⟨y,hy⟩ := shift_mark a p (he.symm ▸ hx) N
  refine ⟨y,?_⟩
  unfold markCoord
  rw [c.pass.loc_lift]
  exact hy.trans (congrArg (· + (N:ℂ)) he)

theorem couple_unbounded (c : Couple W g idx) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) (R : ℝ) :
    ∃ y : c.Z.Mark, R < ‖markCoord (g (idx j)) (c.pass.lift y)‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R + ‖W.a (g (idx j))‖)
  obtain ⟨y,hy⟩ := couple_shift c j hx N
  refine ⟨y,?_⟩
  rw [hy]
  have h := norm_sub_le (W.a (g (idx j)) + (N:ℂ)) (W.a (g (idx j)))
  rw [add_sub_cancel_left,Complex.norm_natCast] at h
  linarith

end AbsoluteHodge.Bridge

