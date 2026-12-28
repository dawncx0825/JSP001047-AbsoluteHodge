module
public import Bridge.OrbitRealStation
public import Bridge.OrbitRealNearbyTube
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubClosed
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLCompact

/-! Low compact-support vanishing for the ordinary member off the
constant base locus. Every complex parameter is allowed. -/
@[expose] public noncomputable section
set_option maxHeartbeats 710000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open AlgebraicGeometry CategoryTheory SFT Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cultivation WeakLefschetz

theorem compact_low (wl : WeakLefschetz.Compact) {k : Type} [Field k] (s : k →+* ℂ)
    {Y : SchFT k} (U : Y.X.Opens) (d : ℕ)
    (pr : IsProper Y.π) (sm : Smooth (Y.openSub U).π) (af : IsAffine (Y.openSub U).X)
    (dm : ∀ x, (Y.openSub U).π.rdim x = d) {i : ℤ} (lt : i < d) :
    Subsingleton (subH ℚ (Y.anSet (Sp.pt s) (U : Set _)ᶜ) i) := by
  let a := Y.openImm U
  let b := Y.closedImm (Scheme.IdealSheafData.vanishingIdeal a.hom.opensRange.compl)
  have pp : PDPair b a d := ⟨a.truePair_vanishingIdeal,pr,sm,dm⟩
  have := wl s b a d pp i lt
  have e : range b.hom = (U : Set _)ᶜ := by
    have h : range a.hom = (U : Set _) := by rw [show a.hom = U.ι from rfl,Scheme.Opens.range_ι]
    rw [← h,pp.range,compl_compl]
  exact (subEquiv ℚ (b.an (Sp.pt s)) _ (b.isEmbedding_an _) (b.range_an_eq _ e) i).injective.subsingleton

variable {F : Farm} {G : TameFamily F} {a : G.good}
    {K : Cube (Fin F.n) ⥤ SchFT ℂ}

abbrev base (G : TameFamily F) (a : G.good) : Set (G.Y a) := (G.patch a F.U)ᶜ

theorem station_low (wl : WeakLefschetz.Compact)
    (z : TameFamily.Station (G := G) (RingHom.id ℂ) K a)
    {i : ℤ} (lt : i < F.r) : Subsingleton (subH ℚ (base G a) i) := by
  have low := compact_low wl (RingHom.id ℂ) (Y := z.Y) (z.p ⁻¹ᵁ F.U) F.r z.proper
    (z.piece_smooth _) z.affine (z.piece_dim _) lt
  have e : z.point ⁻¹' base G a = z.Y.anSet (Sp.pt (RingHom.id ℂ))
      ((z.p ⁻¹ᵁ F.U : z.Y.X.Opens) : Set _)ᶜ :=
    Set.ext fun y => not_congr (z.point_locus F.U y)
  rw [← e] at low
  exact (subPull_bijective_homeomorph ℚ _ z.homeo _ i).injective.subsingleton

variable {σ : Type} [Fintype σ] {A : Trial F σ} (D : Ambient.Centered A)
    [Analytic.Connectivity] [AnalyticMoves]

theorem ordinary_low (wl : WeakLefschetz.Compact) (x : D.family.good) {i : ℤ} (lt : i < F.r) :
    Subsingleton (subH ℚ (base D.family x) i) := by
  let y := (P.coordinates σ).symm x.val
  have hy : P.coordinates σ y = x.val := (P.coordinates σ).apply_symm_apply _
  have ok : ∀ z, IsUnit (Sp.raw D.q (y.hom z)) := by
    intro z
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    change IsUnit (Sp.raw D.q y.support)
    rw [← D.mem_good,hy]
    exact x.property
  obtain ⟨K,M,_,read⟩ := D.model (u := y.hom) ok
  have e : M.g (Sp.pt (RingHom.id ℂ)) = x := by
    apply Subtype.ext
    rw [read,y.pt_hom_id,hy]
  exact station_low wl (Projection.station M e) lt

end AbsoluteHodge.Bridge.Disk.Nearby
