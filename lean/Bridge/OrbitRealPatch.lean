module
public import Bridge.OrbitRealHomotopy
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Move a compact system of captured loops into the right half-plane.
All positive power substitutions then lift those loops with the same
base change. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

variable {S E J : Type} [TopologicalSpace S] [TopologicalSpace E]

theorem positive_root (t : C(S,ℂ)) (h : ∀ s, 0 < (t s).re) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : C(S,ℂ), ∀ s, w s ^ n = t s := by
  have hl : Continuous (fun s => Complex.log (t s)) :=
    continuous_iff_continuousAt.mpr fun s => t.continuous.continuousAt.clog
      (Complex.mem_slitPlane_iff.mpr (.inl (h s)))
  refine ⟨⟨fun s => Complex.exp (Complex.log (t s) / n),
    Complex.continuous_exp.comp (hl.div_const _)⟩,fun s => ?_⟩
  change Complex.exp (Complex.log (t s) / n) ^ n = t s
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact Complex.exp_log (fun e => (h s).ne (by rw [e]; rfl))

def zoom (k : ℕ) (t : ℂ) := (t-2) * k

theorem away_roots (Q : Polynomial ℚ) (h : Q ≠ 0) {a : ℂ} (ha : a ≠ 2) :
    ∀ᶠ k : ℕ in atTop, Polynomial.aeval (zoom k a) Q ≠ 0 := by
  have inj : Function.Injective (fun k : ℕ => zoom k a) :=
    fun _ _ h => Nat.cast_injective (R := ℂ) (mul_left_cancel₀ (sub_ne_zero.mpr ha) h)
  have fin := (Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero
    (f := algebraMap ℚ ℂ) h)).preimage inj.injOn
  rw [← Nat.cofinite_eq_atTop]
  simp only [Polynomial.aeval_def,← Polynomial.eval_map]
  exact Filter.mem_cofinite.mpr (fin.subset fun _ hk => not_not.mp hk)

variable [CompactSpace S]

theorem capture_patch {U : Set E} (ho : IsOpen U) {x : U} {γ : J → πpath x x}
    {g : C(S,U)} (h : Captures g γ) (z : C(S,ℂ)) (P : C(ℂ × E,E))
    (fit : ∀ y, P (2,y) = y) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≠ 0 → ∃ (w : C(S,ℂ)) (f : C(S,U)),
      (∀ a, zoom k (w a ^ n) = z a) ∧ (∀ a, (f a).val = P (w a ^ n,g a)) ∧ Captures f γ := by
  let T : C(ℂ × S,ℂ) := ⟨fun u => 2 + z u.2 * u.1,by fun_prop⟩
  let F : C(ℂ × S,E) := ⟨fun u => P (T u,g u.2),by fun_prop⟩
  have h0 : ∀ a, F (0,a) = g a := by intro a; simp [F,T,fit]
  obtain ⟨V,R,hV,_,hv,hr,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℂ))) (isCompact_univ (X := S))
    (isOpen_lt (continuous_const (y := (0:ℝ))) (Complex.continuous_re.comp T.continuous)) (by
      rintro ⟨z,a⟩ ⟨rfl : z = 0,_⟩
      simp [T])
  have tk : Tendsto (fun k : ℕ => (k : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [tk.eventually (capture_deform ho h F h0),
    tk (hV.mem_nhds (hv (Set.mem_singleton _))),eventually_gt_atTop 0] with k hk hk' hpos
  obtain ⟨f,hf,cap⟩ := hk
  let t : C(S,ℂ) := ⟨fun a => T ((k : ℂ)⁻¹,a),by fun_prop⟩
  intro n hn
  obtain ⟨w,hw⟩ := positive_root t (fun a => sub ⟨hk',hr trivial⟩) hn
  refine ⟨w,f,fun a => ?_,fun a => ?_,cap⟩
  · rw [hw]
    change (2 + z a * (k : ℂ)⁻¹ - 2) * k = z a
    rw [add_sub_cancel_left,mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'),mul_one]
  · rw [hw]
    exact hf a

end AbsoluteHodge.Bridge.Disk
