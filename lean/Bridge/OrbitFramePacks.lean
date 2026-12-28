module
public import Bridge.OrbitFrameFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment

/-! Zero-weight, two-slot source and target. All three arrows use the
same integral B and the same complex right inverse. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds.ArithmeticOrbits PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] {q : ℕ} [NeZero q] {k : ℕ → ℝ}
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}

def step {m : Type} (f : (m → ℂ) →ₗ[ℂ] ℂ) : Tape ℂ m :=
  fun i => if i ≤ 0 then ⊤ else if i = 1 then LinearMap.ker f else ⊥

def active (e : n → ℤ) : Tape ℂ n :=
  step (show (n → ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun x => (fun i => (e i : ℂ)) ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ })

def targetActive (q : ℕ) [NeZero q] : Tape ℂ (Fin q) :=
  step (LinearMap.proj 0)

def source (u : Ultrafilter ℕ) (e : n → ℤ) (N : ℕ) (G : Filtration n)
    (π : Proj n q) (L : Lift n q) : Pack u n :=
  Pack.two 0 (fuse u fun _ => active e) (fuse u fun _ => trimmed N G π L)

def target (u : Ultrafilter ℕ) (B : ℕ → Matrix (Fin q) n ℤ)
    (G : Filtration n) (π : Proj n q) (L : Lift n q) : Pack u (Fin q) :=
  Pack.two 0 (fuse u fun _ => targetActive q) (fuse u fun j => dormant G π L (B j))

theorem step_fits {m : Type} (f : (m → ℂ) →ₗ[ℂ] ℂ) : Fits 1 (step f) where
  anti := by
    intro i j hij
    unfold step
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  lo := by norm_num [step]
  hi := by norm_num [step]

private theorem step_maps {m : Type} {f : (n → ℂ) →ₗ[ℂ] ℂ} {g : (m → ℂ) →ₗ[ℂ] ℂ}
    (M : Matrix m n ℂ) (h : ∀ x, f x = 0 → g (M *ᵥ x) = 0) :
    Maps (step f) (step g) M := by
  intro i x hx
  unfold step at hx ⊢
  split_ifs at hx ⊢
  · trivial
  · exact h x hx
  · rw [Submodule.mem_bot] at hx
    rw [hx,mulVec_zero];exact Submodule.zero_mem _

variable {e : n → ℤ}

theorem active_maps (j : ℕ) (h0 : B j 0 = e) :
    Maps (active e) (targetActive q) (castB (B j)) :=
  step_maps _ (Normal.active_maps j h0)

theorem Normal.right_active (h : Normal k B G π L) (j : ℕ) (h0 : B j 0 = e) :
    Maps (targetActive q) (active e) (right (B j) L) :=
  step_maps _ (h.active_lifts j h0)

omit [NeZero q] in
theorem Normal.right_dormant (h : Normal k B G π L) (j N : ℕ) :
    Maps (dormant G π L (B j)) (trimmed N G π L) (right (B j) L) :=
  fun i x hx => h.dormant_lifts j N i ⟨x,hx,rfl⟩

variable [DecidableEq n] {H : Pairing n}

omit [NeZero q] in
theorem Normal.maps_dormant (h : Normal k B G π L) (hg : H.Pure G) (j : ℕ) :
    Maps (trimmed H.L G π L) (dormant G π L (B j)) (castB (B j)) :=
  fun i x hx => h.dormant_maps hg j i ⟨x,hx,rfl⟩

omit [NeZero q] in
theorem Normal.dormant_fits (h : Normal k B G π L) (hg : H.Pure G) (j : ℕ) :
    Fits H.L (dormant G π L (B j)) where
  anti := fun _ _ hi => Submodule.map_mono (Submodule.map_mono (hg.anti hi))
  lo := by
    have hs : Function.Surjective (coord (B j) L).mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (h.unit j))
    rw [dormant,hg.top,Submodule.map_top,LinearMap.range_eq_top.mpr h.surj,
      Submodule.map_top,LinearMap.range_eq_top.mpr hs]
  hi := by simp [dormant,hg.bot]

omit [NeZero q] in
theorem trimmed_fits (hg : H.Pure G) (π : Proj n q) (L : Lift n q) :
    Fits H.L (trimmed H.L G π L) where
  anti := by
    intro i j hij
    unfold trimmed
    split_ifs <;> first | exact le_top | exact Submodule.map_mono (Submodule.map_mono (hg.anti hij)) | omega
  lo := by simp [trimmed]
  hi := by
    rw [trimmed,ite_eq_right (by omega),hg.bot,Submodule.map_bot,Submodule.map_bot]

end AbsoluteHodge.Bridge.OrbitFrame
