module
public import Bridge.OrbitRealSlopeCoord
public import Bridge.OrbitRealTubeExtend
public import Bridge.OrbitRealTubeSpecializes

/-! The actual projective closure and its omitted subset satisfy
the hypotheses of the specialization argument. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt SFT Topology Filter
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti Nearby

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    (D : Centered A) {c : Bubble σ} (j : Arc.BoundaryJet c)
    {Y W : SchFT ℚ} {i : Y ⟶ chart F} {a : Y ⟶ W}

theorem coord_cut (hi : i.hom.IsHypersurface (naive A c)) [IsOpenImmersion a.hom]
    (y : Y.pt ratCx) {d : ℚ[X]} (hd : aeval (finiteCoord i y).2 d ≠ 0)
    (hq : aeval (finiteCoord i y).2 j.q ≠ 0) :
    a.an ratCx y ∈ exterior (A := A) j i a d ↔ (finiteCoord i y).1 ∈ fixedSet A := by
  have eq := slope_omitted j hd hq (coord_hit hi y)
  change (restore F (finiteCoord i y)).support ∉ openSlope A j d ↔ _ at eq
  rw [coord_eq,support_pt] at eq
  exact (not_congr ((a.isOpenEmbedding_an ratCx).injective.mem_set_image)).trans eq

theorem chart_at_zero (hi : i.hom.IsHypersurface (naive A c)) (a : Y ⟶ W)
    [IsOpenImmersion a.hom] {d : ℚ[X]} (hd : d.eval 0 ≠ 0) :
    ∃ T ∈ 𝓝 (0:ℂ), ∃ (p : W.pt ratCx → ℂ) (ρ : W.pt ratCx → F.X.pt ratCx),
      Track p ρ (exterior (A := A) j i a d) (locus A c) (fixedSet A) T := by
  let T := {z : ℂ | aeval z d ≠ 0} ∩ {z : ℂ | aeval z j.q ≠ 0} ∩ {(1 : ℂ)}ᶜ
  have o : IsOpen T := ((isOpen_ne_fun d.continuous_aeval continuous_const).inter
    (isOpen_ne_fun j.q.continuous_aeval continuous_const)).inter isClosed_singleton.isOpen_compl
  have n : T ∈ 𝓝 (0:ℂ) := inter_mem (inter_mem (near_unit hd) (near_unit j.unit))
    (isClosed_singleton.isOpen_compl.mem_nhds zero_ne_one)
  obtain ⟨y⟩ : Nonempty (F.A.pt ratCx) := inferInstance
  refine ⟨T,n,chart_track (a.isOpenEmbedding_an ratCx) (coord_emb hi)
    ((F.X.openImm F.U).an ratCx y) o (fun k => k.2 rfl) (coord_hit hi)
    (fun _ _ _ hb => coord_onto hi hb)
    (fun y hy => coord_cut j hi y hy.1.1 hy.1.2) (fun _ _ => locus_edge j A)⟩

include j in
theorem model_low (wl : WeakLefschetz.Compact) (o : 1 ∈ c.safe D.good) :
    ∃ (W : SchFT ℚ) (E : Set (W.pt ratCx)), ∃ T ∈ 𝓝 (0:ℂ),
      ∃ (p : W.pt ratCx → ℂ) (ρ : W.pt ratCx → F.X.pt ratCx),
        Track p ρ E (locus A c) (fixedSet A) T ∧ Subsingleton (subH ℚ E F.r) := by
  obtain ⟨Y,i,W,a,hi,pr,op⟩ := closed_chart A c
  obtain ⟨d,hd,low⟩ := D.exterior_low j i a wl hi o
  obtain ⟨T,ht,p,ρ,h⟩ := chart_at_zero j hi a hd
  exact ⟨W,_,T,ht,p,ρ,h,low⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
