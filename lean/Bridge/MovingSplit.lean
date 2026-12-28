module
public import Bridge.OrbitFramePanel
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-! Transport filtered splittings at a single point along convergent marks.
The correction to a lifted retraction stays invertible near the point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {u : Ultrafilter ℕ} {z : ℕ → W.Mark}
    {X : W.Mark → Tape ℂ m} {Y : W.Mark → Tape ℂ n}

theorem near_identity {A : ℕ → Matrix n n ℂ}
    (h : Tendsto A u (𝓝 1)) :
    Tendsto (fun j => (A j)⁻¹) u (𝓝 1) ∧ ∀ᶠ j in u, IsUnit (A j) := by
  have c : ContinuousAt (fun M : Matrix n n ℂ => M⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  refine ⟨by simpa [Function.comp_def] using c.tendsto.comp h,?_⟩
  have d := (continuous_id.matrix_det (n := n) (R := ℂ)).continuousAt.tendsto.comp h
  filter_upwards [d.eventually (isOpen_ne.mem_nhds (show (1 : Matrix n n ℂ).det ≠ 0 by simp))] with j hj
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj)

theorem Moves.along (h : Moves X) (hz : Tendsto z u (𝓝 W.zero)) :
    ∃ A : ℕ → Matrix m m ℂ, Tendsto A u (𝓝 1) ∧
      ∀ᶠ j in u, push (A j) (X W.zero) = X (z j) := by
  obtain ⟨r,t,p,hp,he⟩ := exists_portal W.zero
  obtain ⟨M,hM,ha,hm⟩ := h r p _ hp.glass he
  have hc : ContinuousAt M (view t W.zero) :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  have ht := ((continuous_view t).tendsto W.zero).comp hz
  refine ⟨fun j => M (view t (z j)),hM ▸ hc.tendsto.comp ht,?_⟩
  have hs := hp.target
  rw [he] at hs
  filter_upwards [ht.eventually hm,hz.eventually hs] with j h e
  simpa only [Function.comp_apply,he,e] using h

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem matrix_limit {r : Type} {P : ℕ → Matrix m n ℂ} {Q : ℕ → Matrix n r ℂ}
    {A : Matrix m n ℂ} {B : Matrix n r ℂ} (p : Tendsto P u (𝓝 A))
    (q : Tendsto Q u (𝓝 B)) : Tendsto (fun j => P j * Q j) u (𝓝 (A * B)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro l
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp p i) a).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp q a) l)

theorem lift_maps (hx : Moves X) (hy : Moves Y) (hz : Tendsto z u (𝓝 W.zero))
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) :
    ∃ C : ℕ → Matrix m n ℂ, Tendsto C u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (C j) := by
  obtain ⟨P,p,ep⟩ := hx.along hz
  obtain ⟨Q,q,eq⟩ := hy.along hz
  obtain ⟨t,unit⟩ := near_identity q
  refine ⟨fun j => P j * B * (Q j)⁻¹,?_,?_⟩
  · simpa using matrix_limit (matrix_limit p (tendsto_const_nhds (x := B))) t
  filter_upwards [ep,eq,unit] with j hp hq hu
  have inv : Maps (Y (z j)) (Y W.zero) (Q j)⁻¹ :=
    push_le.mp (by rw [← hq,push_left hu])
  have fwd : Maps (X W.zero) (X (z j)) (P j) := push_le.mp hp.le
  exact (fwd.mul hb).mul inv


theorem retraction_along (hx : Moves X) (hy : Moves Y) (hz : Tendsto z u (𝓝 W.zero))
    {A : Matrix n m ℂ} (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) (he : B * A = 1) :
    ∃ D : ℕ → Matrix m n ℂ, Tendsto D u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (D j) ∧ D j * A = 1 := by
  obtain ⟨C,t,hm⟩ := lift_maps hx hy hz hb
  have ht := matrix_limit t (tendsto_const_nhds (x := A))
  rw [he] at ht
  obtain ⟨inv,unit⟩ := near_identity ht
  refine ⟨fun j => (C j * A)⁻¹ * C j,by simpa using matrix_limit inv t,?_⟩
  filter_upwards [unit,ha,hm] with j hu a c
  have eq := (c.mul a).push_eq hu
  have hi : Maps (X (z j)) (X (z j)) (C j * A)⁻¹ :=
    push_le.mp (by simpa only [eq] using (push_left hu (X (z j))).le)
  refine ⟨hi.mul c,?_⟩
  rw [Matrix.mul_assoc,matL hu]

theorem section_along (hx : Moves X) (hy : Moves Y) (hz : Tendsto z u (𝓝 W.zero))
    {A : Matrix n m ℂ} (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) (he : A * B = 1) :
    ∃ D : ℕ → Matrix m n ℂ, Tendsto D u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (D j) ∧ A * D j = 1 := by
  obtain ⟨C,t,hm⟩ := lift_maps hx hy hz hb
  have ht := matrix_limit (tendsto_const_nhds (x := A)) t
  rw [he] at ht
  obtain ⟨inv,unit⟩ := near_identity ht
  refine ⟨fun j => C j * (A * C j)⁻¹,by simpa using matrix_limit t inv,?_⟩
  filter_upwards [unit,ha,hm] with j hu a c
  have eq := (a.mul c).push_eq hu
  have hi : Maps (Y (z j)) (Y (z j)) (A * C j)⁻¹ :=
    push_le.mp (by simpa only [eq] using (push_left hu (Y (z j))).le)
  refine ⟨c.mul hi,?_⟩
  rw [← Matrix.mul_assoc,matR hu]

end AbsoluteHodge.Bridge.OrbitFrame
