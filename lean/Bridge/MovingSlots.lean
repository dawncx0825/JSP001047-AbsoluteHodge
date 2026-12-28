module
public import Bridge.MovingSplit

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

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem germ_moderate (k : LogScale u) {P : ℕ → Matrix n m ℂ}
    (h : Tendsto P u (𝓝 A)) : k.log.All .sub (matrixGerm u P) := by
  intro i j
  have e := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j).norm
  exact k.log.sub_of_bounded (‖A i j‖ + 1)
    (e.eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos)))

variable (k : LogScale u)

theorem injective_slot
    (hx : Moves X) (hy : Moves Y) (hz : Tendsto z u (𝓝 W.zero))
    (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    (hb : ∃ B, Maps (Y W.zero) (X W.zero) B ∧ B * A = 1) :
    ∃ D, Maps (fuse u fun j => Y (z j)) (fuse u fun j => X (z j)) D ∧
      D * matrixGerm u (fun _ => A) = 1 ∧ k.log.All .sub D := by
  obtain ⟨B,h,e⟩ := hb
  obtain ⟨C,t,w⟩ := retraction_along hx hy hz ha h e
  refine ⟨matrixGerm u C,fuse_maps (w.mono fun _ a => a.1),?_,germ_moderate k t⟩
  rw [← matrixGerm_mul]
  exact (matrixGerm_congr (N := fun _ => 1) (w.mono fun _ a => a.2)).trans (matrixGerm_one _)

theorem surjective_slot
    (hx : Moves X) (hy : Moves Y) (hz : Tendsto z u (𝓝 W.zero))
    (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    (hb : ∃ B, Maps (Y W.zero) (X W.zero) B ∧ A * B = 1) :
    ∃ D, Maps (fuse u fun j => Y (z j)) (fuse u fun j => X (z j)) D ∧
      matrixGerm u (fun _ => A) * D = 1 ∧ k.log.All .sub D := by
  obtain ⟨B,h,e⟩ := hb
  obtain ⟨C,t,w⟩ := section_along hx hy hz ha h e
  refine ⟨matrixGerm u C,fuse_maps (w.mono fun _ a => a.1),?_,germ_moderate k t⟩
  rw [← matrixGerm_mul]
  exact (matrixGerm_congr (N := fun _ => 1) (w.mono fun _ a => a.2)).trans (matrixGerm_one _)

end AbsoluteHodge.Bridge.OrbitFrame
