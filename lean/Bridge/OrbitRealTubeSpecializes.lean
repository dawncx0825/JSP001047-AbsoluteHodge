module
public import Bridge.OrbitRealTubeDetect

/-! Specialization is injective for a choice of passage arbitrarily
near the cusp whenever the total space off the base locus has zero
compactly supported middle cohomology. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Set Filter Topology Metric
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Nearby
variable [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} (P : O.D.Platform H)
    {c : Bubble O.σ} (N : Nearby.Extension F.special F.pad.r)
    {X : Type} [TopologicalSpace X] [T2Space X]
    {p : X → ℂ} {ρ : X → F.pad.X.pt ratCx} {E : Set X} {T : Set ℂ}
    (h : Track p ρ E (Centered.locus O.A c) (Centered.fixedSet O.A) T)
include h

theorem specializes_near (wl : WeakLefschetz.Compact)
    (j : Arc.BoundaryJet c) (o : 1 ∈ c.safe O.D.good) (t : T ∈ 𝓝 (0:ℂ))
    (sub : Subsingleton (subH ℚ E F.pad.r)) (U : Set ℂ) (u : U ∈ 𝓝 (0:ℂ)) :
    ∃ z ∈ U, z ≠ 0 ∧ ∃ L : Passage P N c z, Specializes P L.sp := by
  have good : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → z ∈ c.safe O.D.good :=
    eventually_nhdsWithin_iff.mp (O.D.punctured o)
  have near := Centered.tube O.A j N.op (fun _ e => N.sub e)
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem t u) (inter_mem good near))
  have i : ball (0:ℂ) r ⊆ T := fun _ hx => (m hx).1.1
  have ok : ∀ z ∈ ball (0:ℂ) r, z ≠ 0 → z ∈ c.safe O.D.good := fun _ hz => (m hz).2.1
  obtain ⟨z,nz,hz,inj⟩ := (O.D.detects h wl j hr i ok sub).exists_fiber
  have : PathConnectedSpace O.D.family.good :=
    isPathConnected_iff_pathConnectedSpace.mp O.D.family.path_good
  let L : Passage P N c z := ⟨ok _ hz nz,
    fun x => (m hz).2.2 _ (O.D.hit (ok _ hz nz) x),PathConnectedSpace.somePath _ _⟩
  refine ⟨z,(m hz).1.2,nz,L,L.specializes ?_⟩
  have h0 := mem_ball_self (x := (0:ℂ)) hr
  let a := Centered.zero_slice h j (i h0)
  let b := O.D.single h (i hz) L.good
  have f (x : p ⁻¹' ball 0 r) : ρ x.val ∈ N.U :=
    (m x.property).2.2 _ (h.hit _ (i x.property))
  let v : C(p ⁻¹' ball 0 r,N.U) :=
    ⟨fun x => ⟨_,f x⟩,(h.smaller i isOpen_ball).emb.continuous.fst.subtype_mk _⟩
  have e : (v.comp (Support.inc (place hz p))).comp b.chartMap = L.inclusion :=
    ContinuousMap.ext fun x => Subtype.ext (congrArg Prod.fst (b.read x))
  have e₀ : (v.comp (Support.inc (place h0 p))).comp a.chartMap = subIncl N.sub :=
    ContinuousMap.ext fun x => Subtype.ext (congrArg Prod.fst (a.read x))
  intro x y he
  have eq : pullH ℚ v F.pad.r (N.map x) = pullH ℚ v F.pad.r (N.map y) := by
    apply inj
    apply (b.abs F.pad.r).injective
    rw [← pullH_comp_apply ℚ v,← pullH_comp_apply ℚ v,← pullH_comp_apply,← pullH_comp_apply,e]
    exact he
  have eq₀ (w : F.Middle) :
      pullH ℚ a.chartMap F.pad.r (pullH ℚ (Support.inc (place h0 p)) F.pad.r
        (pullH ℚ v F.pad.r (N.map w))) = w := by
    rw [← pullH_comp_apply ℚ v,← pullH_comp_apply,e₀,N.back]
  exact (eq₀ x).symm.trans (by rw [eq];exact eq₀ y)

end AbsoluteHodge.Bridge.Disk.Layers.Front
