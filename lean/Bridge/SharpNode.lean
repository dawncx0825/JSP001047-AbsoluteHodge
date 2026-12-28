module
public import Bridge.SharpExtend
/- Adapted from OpenAI/math, Apache-2.0, see OpenAI-Apache-2.0.txt.
   lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
   revision 0364b3e06d1c3b91010358658966a9ae79491f15
   Changes: separate extension and Morse detection from acyclicity.
   Work in one degree and keep the fiber and transport explicit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti MumfordTate.M.Pencil Milnor Curves Plane VanPacket
open scoped unitInterval
set_option maxHeartbeats 1900000
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {a b : F.good} {n : ℤ} {U V : Set ℂ}

namespace LocalPencil
variable {d : ℕ} {N : Set (F.PB s)} (p : LocalPencil F s d N)
include p

variable {z : F.PB s}

lemma ball (hz : z ∈ N) :
    ∃ r > 0, ∃ j : C(Ball d r,F.PB s), IsOpenEmbedding j ∧ z ∈ range j ∧
      ∀ x, F.pr s (j x) = F.pr s z + quad x.1 := by
  obtain ⟨e,ez,hz,h⟩ := p.morse z hz
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (hz ▸ e.map_source ez))
  have emb : IsOpenEmbedding ((Ball d r).domRestrict e.symm) :=
    e.symm.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion sub (Metric.isOpen_ball.preimage continuous_subtype_val))
  refine ⟨r,hr,⟨_,emb.continuous⟩,emb,
    ⟨⟨e z,by rw [hz]; exact Metric.mem_ball_self hr⟩,e.left_inv ez⟩,
    fun x => (h _ (e.map_target (sub x.2))).trans ?_⟩
  rw [e.right_inv (sub x.2)]
  rfl

lemma circle (hz : z ∈ N) (u : U ∈ 𝓝 (F.pr s z)) {r : ℝ} (hr : 0 < r) :
    ∃ ε, Real.sqrt ε < r ∧ ∃ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ i, F.Over s U (m.circle i) := by
  obtain ⟨q,a,ha,h⟩ := p.links z z hz hz
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨ε,hε,le⟩ := exists_between (show 0 < min (r^2) (min a d) by positivity)
  obtain ⟨l,l'⟩ := lt_min_iff.mp le
  obtain ⟨a',d'⟩ := lt_min_iff.mp l'
  exact ⟨ε,(Real.sqrt_lt hε.le hr.le).mpr l,
    ⟨hε,fun w ne le => q.source ▸ h 0 w ne (le.trans_lt a')⟩,
    fun i => ⟨rfl,sub (by
      change F.pr s z + spin ε i ∈ _
      simpa [dist_eq_norm,norm_spin hε] using d')⟩⟩

/-- Sufficient condition for local invariant cycles. -/
def Live (_ : LocalPencil F s d N) : Prop :=
  Odd d ∨ ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
    ∃ x, F.tr ℚ d m.loop x ≠ x

/-- Near a node there is a meridian. Outside the middle degree
everything extends. In the middle degree the fixed vectors
include the kernel of one functional; when `Live`, all extend. -/
lemma node (hz : z ∈ N) (n : ℤ) :
    ∃ D ∈ 𝓝 (F.pr s z), ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
      ∃ ε, ∃ m : Meridian F.good (line s (F.pr s z)) ε, ∃ hu : F.Over s U m.base,
        (∀ x, (n = d → p.Live) → (n = d → F.tr ℚ n m.loop x = x) → Extends hu x) ∧
        ∃ k : F.E ℚ n m.base →ₗ[ℚ] ℚ,
          ∀ x, k x = 0 → Extends hu x ∧ F.tr ℚ n m.loop x = x := by
  -- Detect the obstruction by restriction to a ball.
  obtain ⟨r,hr,j,hj,zj,eq⟩ := p.ball hz
  have := F.sep
  obtain ⟨D,hD,detect⟩ := Plane.detection (F.pr s) (F.pr_proper s) (F.pr s z) j hj
    (fun y hy yj => p.move _ (fun hn => yj ((p.inj hz hn hy.symm) ▸ zj)))
  refine ⟨D,hD,fun U sub u => ?_⟩
  obtain ⟨ε,l,m,hm⟩ := p.circle hz u hr
  have hu : F.Over s U m.base := m.circle.source ▸ hm 0
  let W := F.pr s ⁻¹' {m.base.1.2}
  have fst : F.fst s ⁻¹' F.Y m.base = W := by
    ext y
    change F.f (F.fst s y) = _ ↔ F.pr s y = _
    rw [F.fst_square]
    exact ⟨fun e => congrArg Prod.snd e,
      fun e => (congrArg _ e).trans hu.base_eq⟩
  have mf : MapsTo (F.fst s) W (F.Y m.base) :=
    fst ▸ mapsTo_preimage _ _
  have lev : j ⁻¹' W = level d r ε := by
    ext y
    change F.pr s (j y) = F.pr s z + (ε : ℂ) ↔ _
    rw [eq,add_right_inj]
    rfl
  have mj : MapsTo j (level d r ε) W := lev ▸ mapsTo_preimage _ _
  let i := (F.fst s).comp j
  have mi : MapsTo i (level d r ε) (F.Y m.base) := mf.comp mj
  let defect := subPull ℚ i mi n
  have lift x (hx : defect x = 0) : Extends hu x := by
    have e := detect _ (sub hu.mem) ℚ n (subPull ℚ (F.fst s) mf n x)
      _ mj lev (by rw [subPull_comp_apply]; exact hx)
    rw [Support.res, subPull_comp_apply] at e
    apply (exact_subForget_subPull ℚ hu.subset n x).mp
    refine Support.zero_of_range ℚ _ _ _ _ ?_ ?_ e ?_
    · exact (F.fst_embedding s).comp .subtypeVal
    · rw [ContinuousMap.coe_comp, preimage_comp, fst]
    · rw [F.fst_range_Z]
      rintro _ ⟨x,rfl⟩
      exact F.Z_mono s sub x.2
  have fixed x (hx : defect x = 0) : F.tr ℚ n m.loop x = x := by
    obtain ⟨y,rfl⟩ := lift x hx
    exact F.tr_lift ℚ n m.circle _ (fun t => (hm t).subset) _ _ y
  have o := level_orientation ℚ d m.pos l
  refine ⟨ε,m,hu,?_⟩
  rcases ne_or_eq n (d : ℤ) with hn|rfl
  · exact ⟨fun x _ _ => lift x ((o.concentrated n hn).elim ..),
      0, fun x _ => let h := (o.concentrated n hn).elim (defect x) 0; ⟨lift x h,fixed x h⟩⟩
  obtain ⟨k⟩ := o.free
  refine ⟨fun x live hx => lift x ?_,
    k.toLinearMap ∘ₗ defect, fun x hx =>
      let h : defect x = 0 := (map_eq_zero_iff k k.injective).mp hx
      ⟨lift x h,fixed x h⟩⟩
  specialize hx rfl
  rcases live rfl with odd | ne
  swap
  · obtain ⟨y,hy⟩ := ne z hz ε m
    apply k.map_eq_zero_iff.mp
    by_contra nz
    have h := fixed (y - (k (defect y) / k (defect x)) • x)
      (k.map_eq_zero_iff.mp (by
        simp only [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]))
    rw [map_sub,map_smul,hx,sub_left_inj] at h
    exact hy h
  -- Fixed classes: rotate the ball along the meridian.
  have e := F.test ℚ d m.circle i (i.comp (antipode d r)) mi (mi.comp maps_antipode)
    (i.comp (rotate d r)) (by simp) (by simp)
    (fun t y hy => by
      change F.f (F.fst s (j (rotate d r (t,y)))) = _
      rw [F.fst_square,eq,quad_rotate hy]
      rfl) x
  rw [Meridian.loop] at hx
  rw [hx, ← subPull_comp_apply ℚ _ maps_antipode _ mi, o.sign, odd.neg_one_pow,
    neg_one_smul] at e
  exact k.map_eq_zero_iff.mp (neg_eq_self.mp (by rw [← map_neg]; exact congrArg k e.symm))

/-- Detection by meridian variations in the middle degree. -/
lemma detect (live : n = d → p.Live) (x : F.E ℚ n a)
    (fixed : n = d → ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ q : πpath a m.base, F.tr ℚ n m.loop (F.tr ℚ n q x) = F.tr ℚ n q x) :
    ∀ b, ∀ hb : F.Over s univ b, ∀ q : πpath a b, Extends hb (F.tr ℚ n q x) := by
  apply p.globalize
  intro z hz
  obtain ⟨D,d,h⟩ := p.node hz n
  exact ⟨D,d,fun U sub u => by
    obtain ⟨ε,m,hu,ext,_⟩ := h U sub u
    exact ⟨_,hu,fun q => ext _ live (fun hn => fixed hn z hz ε m q)⟩⟩
#print axioms node
#print axioms detect
end LocalPencil
end AbsoluteHodge.Bridge.Affine.Pencil
