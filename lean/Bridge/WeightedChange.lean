module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates

/-! Transform the three slots by compatible automorphisms with bounded
entries in the moving coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.FlagInterpolation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {u : Ultrafilter ℕ} {k : LogScale u} {ξ : Splits}

structure BoundedChange (k : LogScale u) (w : n → ℤ) (P : GL n (UltraGerm u ℂ)) : Prop where
  forward : k.log.All .sub (turn k w w P.val)
  backward : k.log.All .sub (turn k w w P⁻¹.val)

def moved (P : GL n (UltraGerm u ℂ)) (X : Pack u n) : Pack u n where
  wt := X.wt
  flag r := push P.val (X.flag r)

variable {X : Pack u m} {Y : Pack u n} {L : GL m (UltraGerm u ℂ)} {R : GL n (UltraGerm u ℂ)}
    {A : Matrix n m (UltraGerm u ℤ)}

theorem moved_valid {N : ℕ} (h : X.Valid N) : (moved L X).Valid N :=
  fun r => (h r).push L.isUnit

theorem moved_maps {F : Tape (UltraGerm u ℂ) m} {G : Tape (UltraGerm u ℂ) n} {B : Matrix n m (UltraGerm u ℂ)}
    (h : Maps F G B) (e : B * L.val = R.val * B) :
    Maps (push L.val F) (push R.val G) B := by
  apply push_le.mp
  rw [← push_mul,e,push_mul]
  exact (push_gc R.val).monotone_l (push_le.mpr h)

theorem moved_arrow (h : X.Arrow k Y A) (e : A.map (glow u) * L.val = R.val * A.map (glow u)) :
    (moved L X).Arrow k (moved R Y) A :=
  ⟨h.small,h.weight,fun i => moved_maps (h.maps i) e⟩

theorem moved_inverse {F : Tape (UltraGerm u ℂ) m} {G : Tape (UltraGerm u ℂ) n} {B : Matrix m n (UltraGerm u ℂ)}
    (h : Maps G F B) : Maps (push R.val G) (push L.val F) (L.val * B * R⁻¹.val) := by
  apply push_le.mp
  rw [← push_mul,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,push_mul]
  exact (push_gc L.val).monotone_l (push_le.mpr h)

variable (l : BoundedChange k X.wt L) (r : BoundedChange k Y.wt R)
    (e : A.map (glow u) * L.val = R.val * A.map (glow u))
include l r e

theorem moved_inj (h : X.Inj k ξ Y A) :
    (moved L X).Inj k ξ (moved R Y) A := by
  refine ⟨moved_arrow h.toArrow e,h.retract,?_⟩
  intro j
  obtain ⟨B,hB,eq,cost⟩ := h.slot j
  refine ⟨_,moved_inverse hB,?_,?_⟩
  · have f : R⁻¹.val * A.map (glow u) = A.map (glow u) * L⁻¹.val := by
      calc
        _ = R⁻¹.val * (A.map (glow u) * L.val) * L⁻¹.val := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
        _ = _ := by rw [e,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
    rw [Matrix.mul_assoc,f,← Matrix.mul_assoc,Matrix.mul_assoc L.val,eq,Matrix.mul_one,Units.mul_inv]
  · change Thin k ξ j (turn k Y.wt X.wt (L.val * B * R⁻¹.val))
    rw [turn_mul k Y.wt X.wt Y.wt,turn_mul k Y.wt X.wt X.wt]
    exact ((Thin.of_sub l.forward).mul cost).mul (Thin.of_sub r.backward)

theorem moved_onto (h : X.Onto k ξ Y A) :
    (moved L X).Onto k ξ (moved R Y) A := by
  refine ⟨moved_arrow h.toArrow e,h.split,?_⟩
  intro j
  obtain ⟨B,hB,eq,cost⟩ := h.slot j
  refine ⟨_,moved_inverse hB,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc R.val,eq,Matrix.mul_one,Units.mul_inv]
  · change Thin k ξ j (turn k Y.wt X.wt (L.val * B * R⁻¹.val))
    rw [turn_mul k Y.wt X.wt Y.wt,turn_mul k Y.wt X.wt X.wt]
    exact ((Thin.of_sub l.forward).mul cost).mul (Thin.of_sub r.backward)

end AbsoluteHodge.Bridge.OrbitFrame
