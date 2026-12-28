module
public import Bridge.OrbitRealSlopeCompact

/-! Compact-support vanishing on the total space of the measuring
arc after removing the base locus and all bad parameters except zero. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt SFT
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti WeakLefschetz

theorem compact_support (wl : WeakLefschetz.Compact) {W V : SchFT ℚ}
    (a : V ⟶ W) [IsOpenImmersion a.hom] [IsProper W.π] [Smooth V.π]
    [IsAffine V.X] {r : ℕ} (dm : ∀ x, V.π.rdim x = r+1) :
    Subsingleton (subH ℚ (range (a.an ratCx))ᶜ r) := by
  let b := W.closedImm (Scheme.IdealSheafData.vanishingIdeal a.hom.opensRange.compl)
  have pp : PDPair b a (r+1) := ⟨a.truePair_vanishingIdeal,inferInstance,inferInstance,dm⟩
  have := wl (algebraMap ℚ ℂ) b a _ pp (r:ℤ) (by omega)
  have e : range (b.an ratCx) = (range (a.an ratCx))ᶜ := by
    rw [a.range_an,b.range_an,pp.range]
    change _ = (W.anSet ratCx (range b.hom))ᶜᶜ
    rw [compl_compl]
  exact (subEquiv ℚ _ _ (b.isEmbedding_an ratCx) e _).injective.subsingleton

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    (D : Centered A) {c : Bubble σ} (j : Arc.BoundaryJet c)
    {Y W : SchFT ℚ} (i : Y ⟶ chart F) (a : Y ⟶ W)

def exterior (d : ℚ[X]) : Set (W.pt ratCx) :=
  (a.an ratCx '' {y : Y.pt ratCx | i.hom y.val.support ∈ openSlope A j d})ᶜ

theorem exterior_low (wl : WeakLefschetz.Compact)
    (hi : i.hom.IsHypersurface (naive A c)) [IsOpenImmersion a.hom] [IsProper W.π]
    (o : 1 ∈ c.safe D.good) :
    ∃ d : ℚ[X], d.eval 0 ≠ 0 ∧ Subsingleton (subH ℚ (exterior (A := A) j i a d) F.r) := by
  have : IsLocallyNoetherian (Cusp.Space F.X) := LocallyOfFiniteType.isLocallyNoetherian (chart F).π
  have := hi.closed
  obtain ⟨d,hd,good⟩ := D.slope_stage j hi o
  let U := i.hom ⁻¹ᵁ openSlope A j d
  let V := Y.openSub U
  let k := Y.openImm U
  have e : V.π = k.hom ≫ i.hom ≫ stage F := Subsingleton.elim ..
  have prop (x : V.X) : V.π.SmoothAt x ∧ V.π.rdim x = F.r+1 := by
    have g := good (k.hom x) x.property
    rw [e]
    exact ⟨(k.hom.smoothAt x).comp g.1,by
      rw [(k.hom.smoothAt x).rdim_comp g.1,rdim_of_etale,zero_add,g.2]⟩
  have : Smooth V.π := smooth_iff_forall_smoothAt.mpr fun x => (prop x).1
  have : IsAffine V.X := (affine_openSlope A j d).preimage i.hom
  have eq : exterior (A := A) j i a d = (range ((k ≫ a).an ratCx))ᶜ := by
    have r : range (k.an ratCx) = {y : Y.pt ratCx | i.hom y.val.support ∈ openSlope A j d} :=
      k.range_an_eq _ (show range k.hom = (U : Set _) from U.range_ι)
    unfold exterior
    rw [← r,← Set.range_comp]
    rfl
  refine ⟨d,hd,?_⟩
  rw [eq]
  have : IsOpenImmersion (k ≫ a).hom := by rw [SFT.comp_hom];infer_instance
  exact compact_support wl (k ≫ a) (fun x => (prop x).2)

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
