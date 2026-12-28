module
public import Bridge.OrbitFrameNearby
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.TwoSheetReturns
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-! Exact precision on the fine disk, propagated from the generators to
every regular function on the marking space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {u : Ultrafilter ℕ} {K : LogScale u}

structure Accurate (K : LogScale u) {W : Hall} (z : ℕ → W.Mark) : Prop where
  close : Tendsto z u (𝓝 W.zero)
  tiny (a : W.A) : K.Tiny (seqGerm u (fun j => W.eval (z j) a - W.eval W.zero a))

omit [Fintype ι] in
theorem accurate_of_generators (gen : Generates W g) {z : ℕ → W.Mark}
    (hz : Tendsto z u (𝓝 W.zero))
    (h : ∀ i, K.Tiny (seqGerm u (fun j => W.eval (z j) (g i) - W.eval W.zero (g i)))) :
    Accurate K z := by
  let a (v : W.A) := seqGerm u fun j => W.eval (z j) v
  let b (v : W.A) := seqGerm u fun _ => W.eval W.zero v
  have bm (v : W.A) : K.Mild (b v) := (K.sub_const (W.eval W.zero v)).isMild
  refine ⟨hz,fun v => ?_⟩
  have hv : v ∈ Algebra.adjoin W.E (Set.range g) := by rw [gen];trivial
  change K.Tiny (a v - b v)
  induction hv using Algebra.adjoin_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact h i
  | algebraMap r =>
    have he : a (algebraMap W.E W.A r) = b (algebraMap W.E W.A r) := by
      apply congrArg (seqGerm u)
      exact funext fun j => ((W.loc (z j)).commutes r).trans ((W.loc W.zero).commutes r).symm
    rw [he,sub_self];exact K.good_zero
  | add x y _ _ hx hy =>
    have aa : a (x+y) = a x + a y := by unfold a;simp_rw [map_add];rfl
    have bb : b (x+y) = b x + b y := by unfold b;simp_rw [map_add];rfl
    rw [aa,bb,add_sub_add_comm]
    exact hx.add hy
  | mul x y _ _ hx hy =>
    have aa : a (x*y) = a x * a y := by unfold a;simp_rw [map_mul];rfl
    have bb : b (x*y) = b x * b y := by unfold b;simp_rw [map_mul];rfl
    have hm : K.Mild (a y) := by simpa using hy.isMild.add (bm y)
    rw [aa,bb,show a x*a y - b x*b y = (a x-b x)*a y + b x*(a y-b y) by ring]
    exact (hx.tiny_mul hm).add ((bm x).mul_tiny hy)

theorem trail_accurate (h : Trail c k γ α) (hu : (u : Filter ℕ) ≤ atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (he : K.height = k.k ∘ φ)
    {z : ℕ → W.Mark} (hz : ∀ᶠ j in u,
      z j ∈ ((c (φ j)).pass.lift ∘ (c (φ j)).link.fine.mark) '' (c (φ j)).link.fine.disk) :
    Accurate K z := by
  have ht := hφ.tendsto_atTop.mono_left hu
  apply accurate_of_generators h.gen
  · intro V hV
    change ∀ᶠ j in u, z j ∈ V
    filter_upwards [hz,ht.eventually (h.closing V hV)] with j hj hV'
    exact Set.mapsTo_iff_image_subset.mp hV'.fine hj
  intro i
  rw [K.tiny_seqGerm]
  intro r hr
  filter_upwards [hz,ht.eventually (h.precision r)] with j hj hp
  obtain ⟨x,hx,hx'⟩ := hj
  rw [← hx',Function.comp_apply,Pass.eval_lift,RingHom.comp_apply,
    show W.eval W.zero (g i) = W.a (g i) by rw [Hall.eval,W.loc_zero];rfl,he,neg_mul]
  exact (norm_le_pi_norm ((c (φ j)).fineB x - W.a ∘ g) i).trans (hp x hx)

end AbsoluteHodge.Bridge.OrbitFrame
