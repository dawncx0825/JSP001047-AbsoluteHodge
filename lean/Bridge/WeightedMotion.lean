module
public import Bridge.MovingSlots
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-! Moving the reference flag inside its weight parabolic. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {u : Ultrafilter ℕ} {z : ℕ → W.Mark}
    {X : W.Mark → Tape ℂ m} {Y : W.Mark → Tape ℂ n}


def AlongWeight (X : W.Mark → Tape ℂ m) (w : m → ℤ) : Prop :=
  ∀ {u : Ultrafilter ℕ} {z : ℕ → W.Mark}, Tendsto z u (𝓝 W.zero) →
    ∃ P : ℕ → Matrix m m ℂ, Tendsto P u (𝓝 1) ∧
      ∀ᶠ j in u, push (P j) (X W.zero) = X (z j) ∧ Weighted w w (P j)

variable {w : m → ℤ} {v : n → ℤ}

theorem weight_inverse {M : Matrix n n ℂ} (hm : Weighted v v M) (hu : IsUnit M) :
    Weighted v v M⁻¹ := by
  have e := (maps_std.mpr hm).push_eq hu
  exact maps_std.mp (push_le.mp (by simpa only [e] using (push_left hu (std (-v))).le))

omit [DecidableEq m] [DecidableEq n] in
theorem weight_mul {I : Type} {d : I → ℤ} {P : Matrix I n ℂ} {Q : Matrix n m ℂ}
    (hp : Weighted v d P) (hq : Weighted w v Q) : Weighted w d (P * Q) :=
  maps_std.mp ((maps_std.mpr hp).mul (maps_std.mpr hq))

theorem lift_weight (hx : AlongWeight X w) (hy : AlongWeight Y v) (hz : Tendsto z u (𝓝 W.zero))
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) (b : Weighted v w B) :
    ∃ C : ℕ → Matrix m n ℂ, Tendsto C u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (C j) ∧ Weighted v w (C j) := by
  obtain ⟨P,p,ep⟩ := hx hz
  obtain ⟨Q,q,eq⟩ := hy hz
  obtain ⟨t,unit⟩ := near_identity q
  refine ⟨fun j => P j * B * (Q j)⁻¹,?_,?_⟩
  · simpa using matrix_limit (matrix_limit p (tendsto_const_nhds (x := B))) t
  filter_upwards [ep,eq,unit] with j hp hq hu
  have inv : Maps (Y (z j)) (Y W.zero) (Q j)⁻¹ :=
    push_le.mp (by rw [← hq.1,push_left hu])
  have fwd : Maps (X W.zero) (X (z j)) (P j) := push_le.mp hp.1.le
  exact ⟨(fwd.mul hb).mul inv,weight_mul (weight_mul hp.2 b) (weight_inverse hq.2 hu)⟩


theorem retraction_weight (hx : AlongWeight X w) (hy : AlongWeight Y v) (hz : Tendsto z u (𝓝 W.zero))
    {A : Matrix n m ℂ} (aW : Weighted w v A) (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) (b : Weighted v w B) (he : B * A = 1) :
    ∃ D : ℕ → Matrix m n ℂ, Tendsto D u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (D j) ∧ Weighted v w (D j) ∧ D j * A = 1 := by
  obtain ⟨C,t,hm⟩ := lift_weight hx hy hz hb b
  have ht := matrix_limit t (tendsto_const_nhds (x := A))
  rw [he] at ht
  obtain ⟨inv,unit⟩ := near_identity ht
  refine ⟨fun j => (C j * A)⁻¹ * C j,by simpa using matrix_limit inv t,?_⟩
  filter_upwards [unit,ha,hm] with j hu a c'
  obtain ⟨c,cW⟩ := c'
  have eq := (c.mul a).push_eq hu
  have hi : Maps (X (z j)) (X (z j)) (C j * A)⁻¹ :=
    push_le.mp (by simpa only [eq] using (push_left hu (X (z j))).le)
  refine ⟨hi.mul c,weight_mul (weight_inverse (weight_mul cW aW) hu) cW,?_⟩
  rw [Matrix.mul_assoc,matL hu]

theorem section_weight (hx : AlongWeight X w) (hy : AlongWeight Y v) (hz : Tendsto z u (𝓝 W.zero))
    {A : Matrix n m ℂ} (aW : Weighted w v A) (ha : ∀ᶠ j in u, Maps (X (z j)) (Y (z j)) A)
    {B : Matrix m n ℂ} (hb : Maps (Y W.zero) (X W.zero) B) (b : Weighted v w B) (he : A * B = 1) :
    ∃ D : ℕ → Matrix m n ℂ, Tendsto D u (𝓝 B) ∧
      ∀ᶠ j in u, Maps (Y (z j)) (X (z j)) (D j) ∧ Weighted v w (D j) ∧ A * D j = 1 := by
  obtain ⟨C,t,hm⟩ := lift_weight hx hy hz hb b
  have ht := matrix_limit (tendsto_const_nhds (x := A)) t
  rw [he] at ht
  obtain ⟨inv,unit⟩ := near_identity ht
  refine ⟨fun j => C j * (A * C j)⁻¹,by simpa using matrix_limit t inv,?_⟩
  filter_upwards [unit,ha,hm] with j hu a c'
  obtain ⟨c,cW⟩ := c'
  have eq := (a.mul c).push_eq hu
  have hi : Maps (Y (z j)) (Y (z j)) (A * C j)⁻¹ :=
    push_le.mp (by simpa only [eq] using (push_left hu (Y (z j))).le)
  refine ⟨c.mul hi,weight_mul cW (weight_inverse (weight_mul aW cW) hu),?_⟩
  rw [← Matrix.mul_assoc,matR hu]

end AbsoluteHodge.Bridge.OrbitFrame
