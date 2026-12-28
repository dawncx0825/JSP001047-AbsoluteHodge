module
public import Bridge.K1RouteClear

/-! Continue the local markings in a full neighborhood of the given
scene. The assigned fast routes and the common positive slack remain
valid on that neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Set Metric Filter Topology

variable [Digit] {V : Chapel} {O : Origin V} {L : TestFamily O}
    {x : Scene V} {y : ∀ j, (V.f j).P.Y}

lemma wind_locally (x : Scene V) : ∀ᶠ w in 𝓝 x, w.2.1 = x.2.1 := by
  let : DiscreteTopology TiltedLaw.wind := inferInstance
  have h : ∀ᶠ z in 𝓝 x.2.1, z = x.2.1 := by simp [nhds_discrete]
  exact continuous_snd.fst.continuousAt.eventually h

lemma moving_mark (j : V.J) (h : L.Plays x j (y j)) :
    ∃ m : Scene V → (V.f j).P.Y, ∀ᶠ w in 𝓝 x, ContinuousAt m w ∧ L.Plays w j (m w) := by
  let P := (V.f j).P
  obtain ⟨e,he,hco⟩ := P.local_co (y j)
  let F := fun w : Scene V => (w.1,w.2.2 j)
  have hc : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝 x) (𝓝 (e (y j))) := by
    rw [← hco]
    change Tendsto F _ (𝓝 ((V.f j).P.co _))
    rw [h.1]
    exact hc.tendsto _
  let m := e.symm ∘ F
  have hm : Tendsto m (𝓝 x) (𝓝 (y j)) := by
    have hs := (e.symm.continuousAt (e.map_source he)).tendsto.comp ht
    rw [e.left_inv he] at hs
    exact hs
  let f := fun z : P.Y => L.point j (P.base z) x.2.1
  have cf (z) : Continuous (f · z) :=
    continuous_const.sub ((O.continuous j).comp P.continuous_base)
  have start : (L.chord j).Sings (f (y j)) (y j) := by
    have base : P.base (y j) = x.1 := congrArg Prod.fst h.1
    unfold f
    rw [base]
    exact h.2
  have nearby := hm.eventually (ShearRoutes.By.moving stride_abides cf start)
  refine ⟨m,?_⟩
  filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source he)),
    wind_locally x,nearby] with w hw wind near
  have co : P.co (m w) = F w := by rw [hco]; exact e.right_inv hw
  have base : P.base (m w) = w.1 := congrArg Prod.fst co
  refine ⟨(e.symm.continuousAt hw).comp hc.continuousAt,co,?_⟩
  unfold f at near
  rw [base,← wind] at near
  exact near

lemma quick_mark (j : V.J) (h : L.Plays x j (y j)) :
    ∃ m : Scene V → (V.f j).P.Y, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ w in 𝓝 x, ContinuousAt m w ∧ L.Fast δ w j (m w) := by
  obtain ⟨m,near⟩ := moving_mark j h
  have start := near.self_of_nhds
  let P := (V.f j).P
  let f := fun z : P.Y => L.point j (P.base z) x.2.1
  have cf (z) : Continuous (f · z) :=
    continuous_const.sub ((O.continuous j).comp P.continuous_base)
  have act : (L.chord j).Sings (f (m x)) (m x) := by
    have base : P.base (m x) = x.1 := congrArg Prod.fst start.2.1
    unfold f
    rw [base]
    exact start.2.2
  refine ⟨m,?_⟩
  filter_upwards [sustained act] with δ fast
  have abide : Abides (LocalRadiusStep P.co δ) := fun _ _ h => h.eventually_nhds
  have run := start.1.eventually (ShearRoutes.By.moving abide cf fast)
  filter_upwards [near,wind_locally x,run] with w hw wind r
  have base : P.base (m w) = w.1 := congrArg Prod.fst hw.2.1
  refine ⟨hw.1,hw.2.1,?_⟩
  unfold f at r
  rw [base,← wind] at r
  exact r

end AbsoluteHodge.Bridge.K1

