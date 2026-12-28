module
public import Bridge.WeightedMotion

/-! Simultaneous control in the three slots from center splittings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {u : Ultrafilter ℕ} {z : ℕ → W.Mark}
    {X : W.Mark → Tape ℂ m} {Y : W.Mark → Tape ℂ n}
    {A : Matrix n m ℂ}

variable {w : m → ℤ} {v : n → ℤ}

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem germ_weight {P : ℕ → Matrix n m ℂ} (h : ∀ᶠ j in u, Weighted w v (P j)) :
    Weighted w v (matrixGerm u P) := by
  apply (weighted_iff ..).mpr
  intro i j lt
  exact Germ.coe_eq.mpr (h.mono fun _ e => (weighted_iff ..).mp e lt)

variable (k : LogScale u)

theorem injective_weighted_slot
    (hx : AlongWeight X w) (hy : AlongWeight Y v) (hz : Tendsto z u (𝓝 W.zero))
    (a : Weighted w v A) (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    (hb : ∃ B, Maps (Y W.zero) (X W.zero) B ∧ Weighted v w B ∧ B * A = 1) :
    ∃ D, Maps (fuse u fun j => Y (z j)) (fuse u fun j => X (z j)) D ∧
      D * matrixGerm u (fun _ => A) = 1 ∧ Weighted v w D ∧ k.log.All .sub D := by
  obtain ⟨B,h,wt,e⟩ := hb
  obtain ⟨C,t,w⟩ := retraction_weight hx hy hz a ha h wt e
  refine ⟨matrixGerm u C,fuse_maps (w.mono fun _ a => a.1),?_,?_,germ_moderate k t⟩
  · rw [← matrixGerm_mul]
    exact (matrixGerm_congr (N := fun _ => 1) (w.mono fun _ a => a.2.2)).trans (matrixGerm_one _)
  · exact germ_weight (w.mono fun _ a => a.2.1)

theorem surjective_weighted_slot
    (hx : AlongWeight X w) (hy : AlongWeight Y v) (hz : Tendsto z u (𝓝 W.zero))
    (a : Weighted w v A) (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    (hb : ∃ B, Maps (Y W.zero) (X W.zero) B ∧ Weighted v w B ∧ A * B = 1) :
    ∃ D, Maps (fuse u fun j => Y (z j)) (fuse u fun j => X (z j)) D ∧
      matrixGerm u (fun _ => A) * D = 1 ∧ Weighted v w D ∧ k.log.All .sub D := by
  obtain ⟨B,h,wt,e⟩ := hb
  obtain ⟨C,t,w⟩ := section_weight hx hy hz a ha h wt e
  refine ⟨matrixGerm u C,fuse_maps (w.mono fun _ a => a.1),?_,?_,germ_moderate k t⟩
  · rw [← matrixGerm_mul]
    exact (matrixGerm_congr (N := fun _ => 1) (w.mono fun _ a => a.2.2)).trans (matrixGerm_one _)
  · exact germ_weight (w.mono fun _ a => a.2.1)

end AbsoluteHodge.Bridge.OrbitFrame
