module
public import Bridge.K1RouteActor

/-! All arithmetic choices converge to the same limiting scene in
the height case. The sign of the square root is fixed by continuity
of the common evaluation and its two possible values. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Set Metric Filter Topology

variable [Digit] {V : Chapel} [T2Space V.T] {I ι : Type}
    [Nonempty I] {u : Ultrafilter ι} {a : ι → Hour V I} {m : Stage V}

lemma center_inside (h : HeightSpread ↑u a)
    (valid : ∀ᶠ n in u, (a n).AdmissibleStage m)
    {t : V.T} (lands : ∀ s ∈ 𝓝 t, ∀ᶠ n in u, (a n).Gathered s)
    {c : ℂ} (nz : c ≠ 0) (small : ‖c‖ < m.r) :
    ∀ j, (t,c) ∈ (V.f j).P.dom := by
  let i : I := Classical.arbitrary I
  let p (n : ι) : (a n).Choice i := Classical.arbitrary _
  have tend : Tendsto (fun n => ((a n).stop (p n)).t) (↑u : Filter ι) (𝓝 t) :=
    fun s hs => (lands s hs).mono fun n hn => hn (p n)
  have ht : t ∈ m.S := m.compact.isClosed.mem_of_tendsto tend (valid.mono fun n hn =>
    hn.zero (p n) ▸ hn.lands (p n) 0 (by simpa using m.size_pos))
  obtain ⟨n,hn,straight⟩ := (valid.and h.straight).exists
  intro j
  have pen := hn.in_pen (p n) j c small
  simp only [Hour.arg,straight,Polynomial.eval₂_X] at pen
  exact m.room j c small t ht c pen
    (mem_ball_self (lt_min (half_pos (norm_pos_iff.mpr nz)) m.size_pos))

omit [T2Space V.T] in
lemma key_constant (key : Key V) (g : V.T → V.A →+* ℂ) (t : V.T)
    (continuous : ContinuousAt (fun b => g b key.val) t) :
    ∀ᶠ b in 𝓝 t, key.showAt (g b) = key.showAt (g t) := by
  let : DiscreteTopology TiltedLaw.wind := inferInstance
  have c : ContinuousAt (fun b => key.showAt (g b)) t := tendsto_subtype_rng.mpr continuous
  exact c.eventually (show ∀ᶠ z in 𝓝 (key.showAt (g t)), z = key.showAt (g t) by
    simp [nhds_discrete])

omit [Digit] in
theorem height_routes : HeightRouteSelection := by
  intro inst V sep I ne ι u a h O m valid c nz small
  obtain ⟨t,g,⟨S,hS,compact⟩,cont,walk,lands,U,hU,joint⟩ := h.chart
  obtain ⟨k,hk⟩ := h.sqrt
  let key : Key V := ⟨k,hk⟩
  let w := key.showAt (g t)
  obtain ⟨L,mark,δ,A,minted,pos,hA,comp,perf⟩ :=
    near_performance O hS compact w c (center_inside h valid lands nz small)
  have flow : ContinuousAt (Function.uncurry V.flow) (t,0) := walk.2.self_of_nhds.1
  have into : ∀ᶠ z : V.T × ℂ in 𝓝 (t,0), V.flow z.1 z.2 ∈ A := by
    apply flow.eventually
    simp only [Function.uncurry_apply_pair,walk.1]
    exact hA
  unfold Filter.Eventually at into
  rw [nhds_prod_eq,mem_prod_iff] at into
  obtain ⟨T,hT,W,hW,all⟩ := into
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hW
  let f := simple_scene V w c
  have cf : Continuous f := continuous_id.prodMk continuous_const
  let route : RouteSelection V := {
    O := O, L := L, key := key, c := c, actor := f '' A, mark := mark,
    compact := comp.image cf, r := min r m.size, good := lt_min hr m.size_pos,
    δ := δ, positive := pos, performs := by
      rintro j _ ⟨b,hb,rfl⟩
      exact (perf b hb).2 j }
  refine ⟨route,rfl,rfl,⟨nz,small,min_le_right ..⟩,minted,?_⟩
  have fixed := key_constant key g t (cont k)
  filter_upwards [lands _ (inter_mem hT fixed),joint,h.straight] with n hn hj hs
  intro i p
  have orient : key.showAt (p.σ.comp (a n).b) = w := by
    rw [← (hj p).2.1]
    exact (hn p).2
  have active (s) (small : ‖s‖ < route.r) : (a n).place p s ∈ A :=
    @all (((a n).stop p).t,s) ⟨(hn p).1,sub (mem_ball_zero_iff.mpr
      (small.trans_le (min_le_left r m.size)))⟩
  have scene (s) : (a n).scene p route.key route.c s = f ((a n).place p s) := by
    change (a n).scene p key c s = f _
    simp only [Hour.scene,Hour.arg,hs,Polynomial.eval₂_X,orient]
    rfl
  constructor
  · intro s h
    rw [scene]
    exact (perf _ (active s h)).1
  · intro s h
    rw [scene]
    exact ⟨_,active s h,rfl⟩

end AbsoluteHodge.Bridge.K1

