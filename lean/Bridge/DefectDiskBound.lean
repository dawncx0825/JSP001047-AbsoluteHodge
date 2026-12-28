module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Schwarz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Gauge
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Disk version of the segment estimate in OpenAI/math 0364b3e0,
BSD/VHS/Travel.lean. Adapt the private peak and tiny lemmas and the
continuation argument there, retaining a uniform exponent independent of
the particular disk, and using only the bounded disk of radius three. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix Metric
open scoped Matrix.Norms.Operator ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
variable {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : ℂ → Fil ι}

private lemma peak {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ t ∈ Icc 0 s, HolFilAt w F (f t))
    {g : M} (hg : Ortho w B (F (f 0)) g)
    (n : ℕ) :
    let S : Set (ℝ × M) := {p | p.1 ∈ Icc 0 s ∧ Ortho w B (F (f p.1)) (g * p.2) ∧
      1 + ‖p.2 - 1‖ ≤ ((y+p.1)/y) ^ n}
    ∃ p ∈ S, ∀ q ∈ S, q.1 ≤ p.1 := by
  intro S
  have closed : IsClosed S := by
    rw [isClosed_iff_forall_filter]
    intro p l ne hS hl
    have hp := (continuous_fst.tendsto p).mono_left hl
    have hp2 := (continuous_snd.tendsto p).mono_left hl
    have he : ∀ᶠ q in l, q ∈ S := le_principal_iff.mp hS
    have hm := isClosed_Icc.mem_of_tendsto hp (he.mono fun _ h => h.1)
    exact ⟨hm,ortho_limit (h _ hm) ((hf.tendsto _).comp hp)
      (tendsto_const_nhds.mul hp2) (he.mono fun _ h => h.2.1),
      le_of_tendsto_of_tendsto (tendsto_const_nhds.add
        (hp2.sub tendsto_const_nhds).norm)
        (((tendsto_const_nhds.add hp).div_const _).pow _) (he.mono fun _ h => h.2.2)⟩
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod
      (isCompact_closedBall 0 (((y+s)/y)^n))).of_isClosed_subset closed
    rintro ⟨t,A⟩ ⟨ht,_,hA⟩
    refine ⟨ht, mem_closedBall_zero_iff.mpr (((mat_cost A).trans hA).trans ?_)⟩
    have h0 : 0 ≤ t := ht.1
    change ((y+t)/y)^n ≤ _
    gcongr; exact ht.2
  have mem : (0,1) ∈ S := by simp [S,hg,hs,hy.ne']
  obtain ⟨p,hp,hm⟩ := compact.exists_isMaxOn ⟨_,mem⟩ continuous_fst.continuousOn
  exact ⟨p,hp,fun q hq => hm hq⟩

private lemma tiny {zpath : ℝ → ℂ} {v : ℂ} {t r : ℝ} {g : ℂ → M} {R : M}
    (hp : HasDerivAt zpath v t)
    (h : NormalAt w B F (zpath t) g R)
    (hr : 0 < r) (n : ℕ)
    (hn : ‖v • R + conj v • Rᴴ‖ < (n:ℝ) / r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ A, Ortho w B (F (zpath (t+u))) (g (zpath t) * A) ∧
      1 + ‖A - 1‖ ≤ ((r+u)/r) ^ n := by
  have hg := h.ortho.self_of_nhds
  let a := fun x => (g (zpath t))⁻¹ * g (zpath x)
  have e : a t = 1 := mat_inv_mul hg.isUnit
  have d : HasDerivAt a (v • R + conj v • Rᴴ) t := by
    have k := (h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp).const_mul
      (g (zpath t))⁻¹
    rw [← mat_inv_mul_cancel hg.isUnit (v • R + _),← h.derivative]
    exact k
  have ht : Tendsto (fun x => zpath (t+x)) (𝓝[>] (0:ℝ)) (𝓝 (zpath t)) :=
    hp.continuousAt.tendsto.comp (by simpa using
      (tendsto_const_nhds (x := t)).add (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds))
  filter_upwards [ht.eventually h.ortho,
    d.tendsto_slope_zero_right.norm.eventually (gt_mem_nhds hn), self_mem_nhdsWithin]
    with u ou (hu : ‖_‖ < _) (pu : 0 < u)
  refine ⟨a (t+u), ?_, ?_⟩
  · simpa [a,mat_mul_cancel hg.isUnit] using ou
  · rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u⁻¹),
        inv_mul_lt_iff₀ pu] at hu
    rw [add_div,div_self hr.ne']
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [div_pos pu hr] : -2 ≤ u / r) n)
    gcongr
    exact hu.le.trans (le_of_eq (by ring))

theorem travel_disk (w : ι → ℤ) :
    ∃ n : ℕ, ∀ {B : M} {F : ℂ → Fil ι}, (∀ z ∈ ball (0:ℂ) 3, GoodAt w B F z) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {g : M}, Ortho w B (F 0) g →
        ∃ A : M, Ortho w B (F s) (g * A) ∧ 1 + ‖A - 1‖ ≤ (1+s)^n := by
  obtain ⟨C,hC,sch⟩ := schwarz w
  obtain ⟨D,hD,bD⟩ := mat_adj_bound (ι := ι)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+D) * C)
  refine ⟨n,?_⟩
  intro B F h s hs hs' g hg
  have high (t : ℝ) (ht : t ∈ Icc 0 s) : dist (t:ℂ) 0 = t := by
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  obtain ⟨⟨t,A⟩,⟨ht,oA,hA⟩,mx⟩ := peak hs zero_lt_one Complex.continuous_ofReal
    (fun t ht => (h _ (mem_ball.mpr (by rw [high _ ht]; linarith [ht.2]))).hol)
    (show Ortho w B (F ((0:ℝ):ℂ)) g by simpa) n
  change t ∈ Icc 0 s at ht
  change Ortho _ _ (F t) (g * A) at oA
  change 1 + ‖A - 1‖ ≤ ((1+t)/1)^n at hA
  rcases ht.2.eq_or_lt with eq|lt
  · subst t; exact ⟨A,oA,by simpa using hA⟩
  exfalso
  have rpos : 0 < 1+t := add_pos_of_pos_of_nonneg zero_lt_one ht.1
  obtain ⟨b,R,normal,hb,hR⟩ := sch rpos (by
    intro z hz
    apply h
    apply mem_ball.mpr
    refine (dist_triangle z (t:ℂ) 0).trans_lt ?_
    rw [high t ht]
    linarith [mem_ball.mp hz]) oA
  have dp : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by simpa [Complex.real_smul] using (hasDerivAt_id' t).smul_const (1:ℂ)
  have speed : ‖(1:ℂ) • R + conj (1:ℂ) • Rᴴ‖ < (n:ℝ)/(1+t) := by
    rw [map_one,one_smul,one_smul]
    refine (norm_add_le ..).trans_lt ?_
    calc
      _ ≤ C/(1+t) + D * (C/(1+t)) := add_le_add hR
        ((bD R).trans (mul_le_mul_of_nonneg_left hR hD))
      _ = (1+D) * C / (1+t) := by ring
      _ < _ := by gcongr
  obtain ⟨u,⟨A',o',h'⟩,hu,hu'⟩ := ((tiny dp normal rpos n speed).and
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < s-t from Ioo_mem_nhdsGT (sub_pos.mpr lt))).exists
  rw [hb,mul_assoc] at o'
  apply (show t < t + u by linarith).not_ge
  apply mx (t+u,A*A')
  have tmem : t+u ∈ Icc 0 s := ⟨by linarith [ht.1],by linarith⟩
  refine ⟨tmem,o', (mat_cost_mul ..).trans
    ((mul_le_mul hA h' (by positivity) (by positivity)).trans ?_)⟩
  change _ ≤ ((1+(t+u))/1)^n
  rw [← mul_pow,mul_comm,div_mul_div_cancel₀ rpos.ne',add_assoc]

end AbsoluteHodge.Bridge.Disk
