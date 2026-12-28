module
public import Bridge.OrbitFrameInverse

/-! Simultaneous extraction of an adapted transverse lift and small right
inverses on one subsequence. No transversality or size hypothesis beyond
full rank and entrywise subpower bounds on the integer matrices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Topology Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec PeriodBounds.ArithmeticOrbits
variable {n : Type} [Fintype n] {q : ℕ} {k : ℕ → ℝ}

theorem small_op {m : Type} [Fintype m] {M : ℕ → Matrix m n ℂ}
    (hk : Tendsto k atTop atTop) (hm : SubpowerNormMatrix atTop k M) :
    Quiet atTop k (fun j => (M j).mulVecLin.toContinuousLinearMap) := by
  intro ε he
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (half_pos he)).comp hk).eventually (eventually_ge_atTop (Fintype.card n : ℝ)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun a => hm i a _ (half_pos he)))]
    with j hj hc hb
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hj.le _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg hj.le _) (norm_nonneg _))).mpr
  intro i
  change ‖∑ a, M j i a * x a‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : n, (k j)^(ε/2) * ‖x‖ := Finset.sum_le_sum (fun a _ => by
      rw [norm_mul]
      exact mul_le_mul (hb i a) (norm_le_pi_norm x a) (norm_nonneg _) (Real.rpow_nonneg hj.le _))
    _ = Fintype.card n * ((k j)^(ε/2) * ‖x‖) := by simp
    _ ≤ _ := by
      rw [← mul_assoc,← add_halves ε,Real.rpow_add hj]
      simpa only [add_halves,Function.comp_apply] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hj.le (ε/2))) (norm_nonneg x)

structure Normal (k : ℕ → ℝ) (B : ℕ → Matrix (Fin q) n ℤ) (G : Filtration n)
    (π : Proj n q) (L : Lift n q) : Prop where
  grows : Tendsto k atTop atTop
  small : SubpowerNormMatrix atTop k B
  charts : ∃ c : ∀ j, Chart (B j), Tendsto (fun j => (c j).P) atTop (𝓝 π) ∧
    ∃ C : ℝ, ∀ j, Transverse (c j) L C
  surj : Function.Surjective π
  real (x : n → ℂ) : π (star x) = star (π x)
  section_eq : Function.RightInverse L π
  adapted (i : ℤ) : ((G i).map π.toLinearMap).map L.toLinearMap ≤ G i
  unit (j : ℕ) : IsUnit (coord (B j) L).det
  coord_small : SubpowerNormMatrix atTop k (fun j => coord (B j) L)
  inv_small : SubpowerNormMatrix atTop k (fun j => (coord (B j) L)⁻¹)
  right_small : SubpowerNormMatrix atTop k (fun j => right (B j) L)

variable {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}

theorem Normal.right_op (h : Normal k B G π L) :
    Quiet atTop k (fun j => (right (B j) L).mulVecLin.toContinuousLinearMap) :=
  small_op h.grows h.right_small

theorem Normal.split (h : Normal k B G π L) (j : ℕ) :
    castB (B j) * right (B j) L = 1 := right_mul (h.unit j)

theorem Normal.lift_eq (h : Normal k B G π L) (j : ℕ) (x : Fin q → ℂ) :
    right (B j) L *ᵥ coord (B j) L *ᵥ x = L x := right_apply (h.unit j) x

variable [DecidableEq n] {H : Pairing n}

theorem frames (B : ℕ → Matrix (Fin q) n ℤ) (hf : ∀ i, Full (B i))
    (hk : Tendsto k atTop atTop) (hb : SubpowerNormMatrix atTop k B) (hg : H.Pure G) :
    ∃ (φ : ℕ → ℕ) (π : Proj n q) (L : Lift n q), StrictMono φ ∧
      Normal (k ∘ φ) (B ∘ φ) G π L := by
  obtain ⟨ψ,π,c,hψ,hp,hs,hr⟩ := extract B hf
  obtain ⟨l,hl,ha⟩ := adapted_section π.toLinearMap hs G hg.anti H.L hg.top hg.bot
  let L := l.toContinuousLinearMap
  have hl' : Function.RightInverse L π := hl
  obtain ⟨C,hC⟩ := uniform_sum hp hl'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  let τ := fun j => N+j
  have ht : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h _
  let φ := ψ ∘ τ
  have hφ : StrictMono φ := hψ.comp ht
  have hk' : Tendsto (k ∘ φ) atTop atTop := hk.comp hφ.tendsto_atTop
  have hb' : SubpowerNormMatrix atTop (k ∘ φ) (B ∘ φ) :=
    fun i a ε he => hφ.tendsto_atTop.eventually (hb i a ε he)
  let u : ∀ j, Chart ((B ∘ φ) j) := fun j => c (τ j)
  have hu (j : ℕ) : Transverse (u j) L C := hN (N+j) (Nat.le_add_right _ _)
  have hi := small_inv hk' hb' (Eventually.of_forall hu)
  exact ⟨φ,π,L,hφ,hk',hb',⟨u,hp.comp ht.tendsto_atTop,C,hu⟩,hs,hr,hl',ha,
    fun j => (hu j).unit,small_coord hk' hb' L,hi,small_right hk' hi⟩

end AbsoluteHodge.Bridge.OrbitFrame
