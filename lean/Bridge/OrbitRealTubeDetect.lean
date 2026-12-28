module
public import Bridge.OrbitRealTubeProbe
public import Bridge.OrbitRealNearbyChoice

/-! A product chart for the actual denominator-cleared hypersurface
reduces ordinary Betti specialization to a single compact-support
vanishing on its total space. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry Set Topology Metric
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti Betti.Support Nearby
variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    {c : Bubble σ}
    {X : Type} [TopologicalSpace X] {p : X → ℂ} {ρ : X → F.X.pt ratCx} {E : Set X}
    {T : Set ℂ} (h : Track p ρ E (locus A c) (fixedSet A) T)

theorem everywhere (E : Set X) {j : ℤ} (sub : Subsingleton (subH ℚ E j)) :
    Subsingleton (piece E univ j) := by
  have s : Nearby.Slice (univ : Set X) id id := by
    refine ⟨.subtypeVal,.id,?_⟩
    exact Set.ext fun x => ⟨fun _ => ⟨⟨x,trivial⟩,rfl⟩,fun _ => ⟨x,rfl⟩⟩
  exact s.low (fun x y (e : x.val = y) => e ▸ Iff.rfl) j sub

include h

theorem zero_slice (j : Arc.BoundaryJet c) (hz : (0:ℂ) ∈ T) :
    Nearby.Slice (Nearby.fiber p 0) (coords p ρ)
      (fun y : F.X.anSet ratCx (F.U : Set _)ᶜ => (y.val,(0:ℂ))) := by
  refine h.slice (singleton_subset_iff.mpr hz)
    (IsEmbedding.of_comp (continuous_subtype_val.prodMk continuous_const)
      continuous_fst .subtypeVal)
    (fun y => ⟨(locus_zero A j _).mpr y.property,rfl⟩) ?_
  rintro _ (rfl : _ = (0:ℂ)) b hb
  exact ⟨⟨b,(locus_zero A j _).mp hb⟩,rfl⟩

theorem zero_closed [T2Space X] (j : Arc.BoundaryJet c) (hz : (0:ℂ) ∈ T) :
    IsClosed (Nearby.fiber p 0) := by
  have := IsProjective.isProper F.X.π
  have : CompactSpace (F.X.pt ratCx) := F.X.π.compactSpace_an _
  have z : IsClosed (F.X.anSet ratCx (F.U : Set _)ᶜ) :=
    F.U.isOpen.isClosed_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp z.isCompact
  have := (zero_slice h j hz).equiv.compactSpace
  exact (isCompact_iff_compactSpace.mpr this).isClosed

theorem detects [Analytic.Connectivity] [AnalyticMoves] [T2Space X] (wl : WeakLefschetz.Compact)
    (j : Arc.BoundaryJet c) {r : ℝ} (hr : 0 < r) (i : ball 0 r ⊆ T)
    (ok : ∀ z ∈ ball (0:ℂ) r, z ≠ 0 → z ∈ c.safe D.good)
    (sub : Subsingleton (subH ℚ E F.r)) :
    Detection p E r F.r where
  pos := hr
  op U ho hi := (h.smaller (hi.trans i) ho).op
  closed := zero_closed h j (i (mem_ball_self hr))
  global := everywhere E sub
  boundary _ hw := h.edge hw i (convex_ball ..)
  low w hw ne := D.low h wl (i hw) (ok w hw ne) (by omega)
  ordinary U hu w hw n :=
    (relPullH_bijective ℚ (face E _) (face E _) (Support.inc (place hw p))
      (rim E (place hw p)) rfl
      (D.full h hw (hu.small.trans i) hu.convex
        (fun _ hz => ok _ (hu.small hz) (fun e => hu.punctured (e ▸ hz))))
      (h.edge hw (hu.small.trans i) hu.convex) n).injective

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
