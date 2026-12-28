module
public import Bridge.OrbitRealArcField

/-! Capturing rational arc with two excluded points and one specified
ordinary point. Pole factors at zero and minus one enforce the two
punctures without changing the map on the right half-plane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Arc
open Filter Topology Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

variable {σ : Type} [Fintype σ] (b : Bubble σ) (k : ℕ)

def pointed : Bubble σ where
  Q := X * (X + 1) * scaled k b.Q
  P i := X * (X + 1) * ((X - 1) * scaled k (b.P i))
  R := X * (X + 1) * ((X - 1) * scaled k b.R)

theorem scaled_eval (z : ℂ) (p : ℚ[X]) :
    aeval z (scaled k p) = aeval (zoom k z) p := by
  rw [scaled,aeval_comp]
  simp [zoom,map_ofNat]

omit [Fintype σ] in
theorem pointed_eval {z : ℂ} (h : 0 < z.re) :
    (aeval z (pointed b k).Q ≠ 0 ↔ aeval (zoom k z) b.Q ≠ 0) ∧
    (pointed b k).val z = (z-1) • b.val (zoom k z) := by
  have n : z * (z+1) ≠ 0 := mul_ne_zero
    (fun e => h.ne (by rw [e];rfl))
    (fun e => by have := congrArg Complex.re e; simp at this; linarith)
  have eq (p : ℚ[X]) :
      (z * (z+1) * ((z-1) * aeval z (scaled k p))) / (z * (z+1) * aeval z (scaled k b.Q)) =
        (z-1) * (aeval (zoom k z) p / aeval (zoom k z) b.Q) := by
    rw [mul_div_mul_left _ _ n,scaled_eval,scaled_eval,mul_div_assoc]
  constructor
  · simp only [pointed,map_mul,map_add,map_one,aeval_X,scaled_eval]
    exact mul_ne_zero_iff_left n
  · apply Prod.ext
    · funext i
      simp only [Bubble.val,pointed,map_mul,map_add,map_one,map_sub,aeval_X]
      exact eq _
    · simp only [Bubble.val,pointed,map_mul,map_add,map_one,map_sub,aeval_X]
      exact eq _

theorem pointed_exists {U : Set (Space σ)} (ho : IsOpen U) (hz : 0 ∈ U)
    {x : U} {n : ℕ} (γ : Fin n → πpath x x) :
    ∃ b : Bubble σ, aeval (0:ℂ) b.Q = 0 ∧ aeval (-1:ℂ) b.Q = 0 ∧
      1 ∈ b.safe U ∧ b.val 1 = 0 ∧ Captures (b.map U) γ := by
  obtain ⟨b,_,_,_,cap⟩ := BubbleTheorem.assemblyStep ho γ (fun _ => 0) 0
  have hn : b.Q ≠ 0 := by
    obtain ⟨u,_⟩ := cap
    exact fun h => u.property.1 (by simp [h])
  obtain ⟨K,hK,hc⟩ := cap.compact
  let := isCompact_iff_compactSpace.mp hK
  let z : C(K,ℂ) := ⟨fun a => a.val.val,by fun_prop⟩
  let t : C(ℂ × K,ℂ) := ⟨fun u => 2 + z u.2 * u.1,by fun_prop⟩
  let F : C(ℂ × K,Space σ) :=
    ⟨fun u => (t u - 1) • (b.map U u.2.val).val,(t.continuous.sub continuous_const).smul
      (continuous_subtype_val.comp ((b.map U).continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have h0 : ∀ a, F (0,a) = (b.map U a.val).val := by
    intro a; simp [F,t];norm_num
  obtain ⟨V,R,hV,_,hv,hr,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℂ))) (isCompact_univ (X := K))
    (isOpen_lt (continuous_const (y := (0:ℝ))) (Complex.continuous_re.comp t.continuous)) (by
      rintro ⟨z,a⟩ ⟨rfl : z = 0,_⟩
      simp [t])
  have tk : Tendsto (fun k : ℕ => (k : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hvv : ∀ᶠ k : ℕ in atTop, (k : ℂ)⁻¹ ∈ V := tk (hV.mem_nhds (hv (Set.mem_singleton _)))
  obtain ⟨k,⟨f,hf,cap'⟩,hk,hq,hp⟩ := ((tk.eventually (capture_deform ho hc F h0)).and
    (hvv.and
      ((away_roots b.Q hn (a := 1) (by norm_num)).and (eventually_gt_atTop 0)))).exists
  have o := pointed_eval b k (z := 1) (by simp)
  have val : (pointed b k).val 1 = 0 := by rw [o.2,sub_self,zero_smul]
  refine ⟨pointed b k,by simp [pointed],by simp [pointed],⟨o.1.mpr hq,val.symm ▸ hz⟩,val,?_⟩
  let w : C(K,ℂ) := ⟨fun a => t ((k : ℂ)⁻¹,a),by fun_prop⟩
  have key (a) : aeval (w a) (pointed b k).Q ≠ 0 ∧ (pointed b k).val (w a) = (f a).val := by
    have e := pointed_eval b k (z := w a) (sub ⟨hk,hr trivial⟩)
    have zoom_eq : zoom k (w a) = z a := by
      change (2 + z a * (k : ℂ)⁻¹ - 2) * k = z a
      rw [add_sub_cancel_left,mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),mul_one]
    rw [zoom_eq] at e
    exact ⟨e.1.mpr a.val.property.1,e.2.trans (hf a).symm⟩
  have hw (a) : w a ∈ (pointed b k).safe U := ⟨(key a).1,by rw [(key a).2];exact (f a).property⟩
  exact cap'.of_factor _ ⟨_,w.continuous.subtype_mk hw⟩ (fun a => Subtype.ext (key a).2)

end AbsoluteHodge.Bridge.Disk.Arc
