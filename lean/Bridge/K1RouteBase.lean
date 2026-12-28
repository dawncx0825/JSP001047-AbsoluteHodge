module
public import Bridge.K1Venue
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof

/-! Select fixed intermediate vertices for all packets near a single
limiting scene, avoiding the auxiliary center. The finite list of
strides gives slack for both directions of each Taylor step. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Set Metric Filter Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

lemma stride_radius {x y : P.Y} (stride : Stride P.co x y)
    (hx : P.base x = P.base y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), LocalRadiusStep P.co δ x y := by
  have ne := (stride.step hx).1
  have pos := dist_pos.mpr ne
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with δ hδ
  have close : ∀ᶠ z : P.Y × P.Y in 𝓝 (x,y), δ < dist (P.z z.1) (P.z z.2) :=
    (((P.continuous_z.comp continuous_fst).dist (P.continuous_z.comp continuous_snd)).continuousAt
      (x := (x,y))).eventually (lt_mem_nhds hδ)
  filter_upwards [stride,close] with z run hz
  intro h
  obtain ⟨_,f,hf,proj,a,b⟩ := run h
  have d := dist_nonneg (x := P.z z.1) (y := P.z z.2)
  have u : ball (P.z z.2) (4 * dist (P.z z.1) (P.z z.2) + δ) ⊆
      ball (P.z z.1) (16 * dist (P.z z.1) (P.z z.2)) :=
    ball_subset_ball' (by rw [dist_comm (P.z z.2) (P.z z.1)]; linarith)
  have v : ball (P.z z.1) (4 * dist (P.z z.2) (P.z z.1) + δ) ⊆
      ball (P.z z.1) (16 * dist (P.z z.1) (P.z z.2)) :=
    ball_subset_ball (by rw [dist_comm]; linarith)
  exact ⟨⟨f,hf.mono u,fun w hw => proj w (u hw),a,b⟩,
    ⟨f,hf.mono v,fun w hw => (proj w (v hw)).trans (Prod.ext h rfl),b,a⟩⟩

lemma sustained {I Z : Type} [Fintype I] [DecidableEq I] {B : Bell P I}
    {x : P.Y} {c : ShearRoutes B Z} {f : Z → ℂ} (h : c.Sings f x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), c.By (LocalRadiusStep P.co δ) f x := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,hr,eq⟩ := h i
  have ok := eventually_all.mpr fun n =>
    stride_radius (hr n) ((r.over n.castSucc).trans (r.over n.succ).symm)
  exact ok.mono fun _ good => ⟨r,good,eq⟩

variable [Digit] {V : Chapel} {O : Origin V}

def StableStart (L : TestFamily O) (x : Scene V)
    (y : ∀ j, (V.f j).P.Y) : Prop :=
  L.Minted ∧ (∀ j, L.Plays x j (y j)) ∧
    ∀ j z, L.point j x.1 x.2.1 z ≠ 0

lemma start_family (O : Origin V) (x : Scene V)
    (hx : ∀ j, (x.1,x.2.2 j) ∈ (V.f j).P.dom) :
    ∃ (L : TestFamily O) (y : ∀ j, (V.f j).P.Y), StableStart L x y := by
  let D := Set.range (fun j => O.loc j x.1)
  let Z := ↥(TiltedLaw.clear D)
  let f (j : V.J) (z : Z) := TiltedLaw.set x.2.1.val z.val - O.loc j x.1
  have den (j : V.J) : DenseRange (f j) := by
    have full : Function.Surjective (fun w : ℂ => w - O.loc j x.1) :=
      fun w => ⟨w + O.loc j x.1,add_sub_cancel_right ..⟩
    exact full.denseRange.comp (TiltedLaw.dense_clear (finite_range _) x.2.1.2)
      (continuous_id.sub continuous_const)
  choose y hy using fun j => (V.f j).P.exists_over (hx j)
  have sel (j : V.J) : ∃ c : ShearRoutes (V.f j).brass.gen Z, c.Clean ∧ c.Sings (f j) (y j) := by
    obtain ⟨d⟩ := ShearRoutes.exists_design ((V.f j).brass.spans.every (V.f j).punctured (y j))
    obtain ⟨c,h⟩ := ShearRoutes.exists_follows (den j) d zero_lt_one
    exact ⟨c,h.1,h.sings⟩
  choose c clean sing using sel
  let L : TestFamily O := ⟨Z,Subtype.val,c,V.baseline,True⟩
  refine ⟨L,y,⟨⟨trivial,clean⟩,rfl⟩,fun j => ⟨hy j,sing j⟩,?_⟩
  intro j z
  exact sub_ne_zero.mpr fun h => z.2 _ x.2.1.2 ⟨j,h.symm⟩

end AbsoluteHodge.Bridge.K1

