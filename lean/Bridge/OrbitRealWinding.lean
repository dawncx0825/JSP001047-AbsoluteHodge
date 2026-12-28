module
public import Bridge.OrbitRealPole

/-! Preserve the finite generating loops under every power substitution
while keeping the same unramified pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Arc
open Filter Topology Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

variable {σ S : Type} [TopologicalSpace S] [CompactSpace S] {U : Set (Space σ)}
    {x : U} {m : ℕ} {γ : Fin m → πpath x x}

theorem further (z : C(S,ℂ)) :
    ∀ᶠ k : ℕ in atTop, ∀ a (t : ℂ), zoom k t = z a → 1 < t.re := by
  let T : C(ℂ × S,ℂ) := ⟨fun u => 2 + z u.2 * u.1,by fun_prop⟩
  obtain ⟨V,R,hV,_,hv,hr,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℂ))) (isCompact_univ (X := S))
    (isOpen_lt (continuous_const (y := (1:ℝ))) (Complex.continuous_re.comp T.continuous)) (by
      rintro ⟨z,a⟩ ⟨rfl : z = 0,_⟩
      norm_num [T])
  have tk : Tendsto (fun k : ℕ => (k : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [tk (hV.mem_nhds (hv (Set.mem_singleton _))),
    eventually_gt_atTop 0] with k hk hpos
  intro a t e
  have he : T ((k:ℂ)⁻¹,a) = t := by
    change 2 + z a * (k:ℂ)⁻¹ = t
    rw [← e,zoom,mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'),mul_one]
    ring
  rw [← he]
  exact sub ⟨hk,hr trivial⟩

def wind (b : Bubble σ) (n : ℕ) : Bubble σ where
  Q := (X+1) * b.Q.comp (X^n)
  P i := (X+1) * (b.P i).comp (X^n)
  R := (X+1) * b.R.comp (X^n)

theorem wind_eval (b : Bubble σ) (n : ℕ) {z : ℂ} (nz : z + 1 ≠ 0) :
    (aeval z (wind b n).Q ≠ 0 ↔ aeval (z^n) b.Q ≠ 0) ∧ (wind b n).val z = b.val (z^n) := by
  constructor
  · simp only [wind,map_mul,map_add,map_one,aeval_X,aeval_comp,map_pow]
    exact mul_ne_zero_iff_left nz
  simp only [wind,Bubble.val,map_mul,map_add,map_one,aeval_X,aeval_comp,map_pow,
    mul_div_mul_left _ _ nz]

theorem wind_good (b : Bubble σ) (j : BoundaryJet b)
    (o : 1 ∈ b.safe U) (v : b.val 1 = 0) {n : ℕ} (hn : n ≠ 0) :
    aeval (0:ℂ) (wind b n).Q = 0 ∧ aeval (-1:ℂ) (wind b n).Q = 0 ∧
      1 ∈ (wind b n).safe U ∧ (wind b n).val 1 = 0 := by
  obtain ⟨e,f⟩ := wind_eval b n (z := 1) (by norm_num)
  rw [one_pow] at e f
  exact ⟨by simp [wind,aeval_comp,hn,j.Q],by simp [wind],
    ⟨e.mpr o.1,by rw [f];exact o.2⟩,f.trans v⟩

theorem off_minus_one {z : ℂ} {n : ℕ} (h : 1 < (z^n).re) : z+1 ≠ 0 := by
  intro e
  have le := h.trans_le (Complex.re_le_norm _)
  rw [eq_neg_of_add_eq_zero_left e,norm_pow,norm_neg,norm_one,one_pow] at le
  exact le.false

variable [Fintype σ]

theorem winding_exists (ho : IsOpen U) (hz : 0 ∈ U) (γ : Fin m → πpath x x) :
    ∃ b : Bubble σ, Nonempty (BoundaryJet b) ∧ 1 ∈ b.safe U ∧ b.val 1 = 0 ∧
      ∀ n : ℕ, n ≠ 0 → Captures ((wind b n).map U) γ := by
  obtain ⟨b,_,_,_,cap⟩ := BubbleTheorem.assemblyStep ho γ (fun _ => 0) 0
  have hn : b.Q ≠ 0 := by
    obtain ⟨u,_⟩ := cap
    exact fun h => u.property.1 (by simp [h])
  obtain ⟨K,hK,hc⟩ := cap.compact
  let := isCompact_iff_compactSpace.mp hK
  let z : C(K,ℂ) := ⟨fun a => a.val.val,by fun_prop⟩
  obtain ⟨k,hk,hf,z0,z1⟩ := ((capture_patch ho hc z neck neck_two).and
    ((further z).and ((away_roots b.Q hn (a := 0) (by norm_num)).and
      (away_roots b.Q hn (a := 1) (by norm_num))))).exists
  obtain ⟨q1,v1⟩ := pole_one b k z1
  refine ⟨pole b k,⟨jet b k z0⟩,⟨q1,v1.symm ▸ hz⟩,v1,?_⟩
  intro n hn
  obtain ⟨w,f,hw,eq,cp⟩ := hk n hn
  have key (a) : aeval (w a) (wind (pole b k) n).Q ≠ 0 ∧
      (wind (pole b k) n).val (w a) = (f a).val := by
    have he := hf a _ (hw a)
    obtain ⟨e,h⟩ := wind_eval (pole b k) n (off_minus_one he)
    have ne : aeval (zoom k (w a ^ n)) b.Q ≠ 0 := by rw [hw];exact a.val.property.1
    obtain ⟨qn,v⟩ := pole_eval b k he.le ne
    rw [hw] at v
    exact ⟨e.mpr qn,h.trans (v.trans (eq a).symm)⟩
  have ok (a) : w a ∈ (wind (pole b k) n).safe U :=
    ⟨(key a).1,by rw [(key a).2];exact (f a).property⟩
  exact cp.of_factor _ ⟨_,w.continuous.subtype_mk ok⟩ (fun a => Subtype.ext (key a).2)

end AbsoluteHodge.Bridge.Disk.Arc
